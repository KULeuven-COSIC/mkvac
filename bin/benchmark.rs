use akvac::mkvak::mkvak::*;
use akvac::mkvak::nizks::*; // just in case of direct types
use akvac::saga::bbs_saga;
use akvac::saga::bbs_saga::*;
use ark_serialize::CanonicalSerialize;
use ark_std::rand::{rngs::StdRng, SeedableRng};
use ark_std::UniformRand;
use std::time::Instant;

// ---------------------------
// Tunables (can override by env):
//   BENCH_ROUNDS=100
//   BENCH_ATTRS=4,8,32,64
//   BENCH_SEED=42
// ---------------------------
const DEFAULT_ROUNDS: usize = 200;
const DEFAULT_ATTRS: &[usize] = &[4, 8, 32, 64];
const DEFAULT_SEED: u64 = 42;

const DEFAULT_FISCHLIN_WORK_W: u64 = 16; // W_work = 2^k (often 4..256), Larger W_work → fewer rounds needed → smaller proof, but more prover hashing per round.
const DEFAULT_IS_FISCHLIN: u8 = 0; // 0 for Fiat-Shamir, 1 for Fischlin

fn env_or_default_is_fischlin() -> u8 {
    std::env::var("IS_FISCHLIN")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(DEFAULT_IS_FISCHLIN)
}

fn env_or_default_fischlin_W() -> u64 {
    std::env::var("FISCHLIN_WORK_W")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(DEFAULT_FISCHLIN_WORK_W)
}

// Utilities to read env (optional)
fn env_or_default_rounds() -> usize {
    std::env::var("BENCH_ROUNDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(DEFAULT_ROUNDS)
}

fn env_or_default_seed() -> u64 {
    std::env::var("BENCH_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(DEFAULT_SEED)
}

fn parse_bench_attrs(value: Option<&str>) -> Vec<usize> {
    let attrs = value
        .into_iter()
        .flat_map(|value| value.split(','))
        .filter_map(|token| token.trim().parse::<usize>().ok())
        .filter(|&count| count > 0)
        .collect::<Vec<_>>();

    if attrs.is_empty() {
        DEFAULT_ATTRS.to_vec()
    } else {
        attrs
    }
}

fn env_or_default_attrs() -> Vec<usize> {
    let value = std::env::var("BENCH_ATTRS").ok();
    parse_bench_attrs(value.as_deref())
}

// ---------- Size helpers ----------
fn ser_len_point(p: &Point) -> usize {
    let mut v = Vec::new();
    p.serialize_compressed(&mut v).unwrap();
    v.len()
}
fn ser_len_scalar(s: &Scalar) -> usize {
    let mut v = Vec::new();
    s.serialize_compressed(&mut v).unwrap();
    v.len()
}
fn ser_len_point_vec(vs: &[Point]) -> usize {
    vs.iter().map(ser_len_point).sum()
}
fn ser_len_scalar_vec(vs: &[Scalar]) -> usize {
    vs.iter().map(ser_len_scalar).sum()
}

#[inline]
fn kib(bytes: usize) -> f64 {
    (bytes as f64) / 1024.0
}

const PAPER_TABLE_HEADER: &str = "| n | Obt1 [ms] | Iss [ms] | Obt2 [ms] | creq [KiB] | bcred [KiB] | cred [KiB] | Present [ms] | VfPres [ms] | pres [KiB] |";
const PAPER_TABLE_DIVIDER: &str =
    "|---:|----------:|---------:|----------:|-----------:|------------:|-----------:|-------------:|-------------:|-----------:|";

fn format_paper_table_row(
    n: usize,
    obt1: (f64, f64),
    iss: (f64, f64),
    obt2: (f64, f64),
    creq_bytes: usize,
    bcred_bytes: usize,
    cred_bytes: usize,
    present: (f64, f64),
    verify: (f64, f64),
    pres_bytes: usize,
) -> String {
    format!(
        "| {n} | {:.2} ± {:.2} | {:.2} ± {:.2} | {:.2} ± {:.2} | {:.1} | {:.1} | {:.1} | {:.2} ± {:.2} | {:.2} ± {:.2} | {:.1} |",
        obt1.0,
        obt1.1,
        iss.0,
        iss.1,
        obt2.0,
        obt2.1,
        kib(creq_bytes),
        kib(bcred_bytes),
        kib(cred_bytes),
        present.0,
        present.1,
        verify.0,
        verify.1,
        kib(pres_bytes),
    )
}

// Sizes of artifacts you’ll likely report in a table:
fn size_saga_sig(sig: &Signature) -> usize {
    // A (Point) + e (Scalar) + MacProof { c, s_x, s_y_vec }
    let mut bytes = 0usize;
    bytes += ser_len_point(&sig.A);
    bytes += ser_len_scalar(&sig.e);
    bytes += ser_len_scalar(&sig.proof.c);
    bytes += ser_len_scalar(&sig.proof.s_x);
    bytes += ser_len_scalar_vec(&sig.proof.s_y_vec);
    bytes
}
fn size_saga_present_tuple(pres: &SAGAPres, C_j_vec: &[Point]) -> usize {
    ser_len_point(&pres.C_A) + ser_len_point(&pres.T) + ser_len_point_vec(C_j_vec)
}

fn size_req_nizk(p: &ReqProof) -> usize {
    let mut bytes = 0usize;
    bytes += ser_len_scalar(&p.c);
    bytes += ser_len_scalar(&p.s_s);
    bytes += p.s_attrs.iter().map(ser_len_scalar).sum::<usize>();
    bytes += p.s_xi_prime.iter().map(ser_len_scalar).sum::<usize>();
    bytes += ser_len_scalar(&p.s_bar_x0);
    bytes += ser_len_scalar(&p.s_bar_nu);
    bytes += ser_len_scalar(&p.s_r);
    bytes += ser_len_scalar(&p.s_e);
    bytes += p.s_xi.iter().map(ser_len_scalar).sum::<usize>();
    bytes += ser_len_scalar(&p.s_eta);
    bytes += ser_len_scalar(&p.s_prod);
    bytes += ser_len_scalar(&p.s_prod_prime);
    bytes += ser_len_point(&p.prod_com);
    bytes
}

// generic helper
// #[inline]
// fn ser_len<T: CanonicalSerialize>(x: &T) -> usize {
//     let mut v = Vec::new();
//     x.serialize_compressed(&mut v).unwrap();
//     v.len()
// }

// Helper: serialized length for a slice of Points
fn ser_len_points(xs: &[Point]) -> usize {
    xs.iter().map(|p| ser_len_point(p)).sum()
}

fn size_req(credreq: &CredReq) -> usize {
    // (C_A, T) + C_j_vec + bar_X0 + bar_Z0 + C_attr + ReqProof
    let mut bytes = 0usize;
    bytes += ser_len_point(&credreq.saga_pres.C_A);
    bytes += ser_len_point(&credreq.saga_pres.T);
    bytes += ser_len_point_vec(&credreq.C_j_vec);
    bytes += ser_len_point(&credreq.bar_X0);
    bytes += ser_len_point(&credreq.bar_Z0);
    bytes += ser_len_point(&credreq.C_attr);

    // ReqProof fields
    let p = &credreq.nizk;
    bytes += ser_len_scalar(&p.c);
    bytes += ser_len_scalar(&p.s_s);
    bytes += ser_len_scalar_vec(&p.s_attrs);
    bytes += ser_len_scalar_vec(&p.s_xi_prime);
    bytes += ser_len_scalar(&p.s_bar_x0);
    bytes += ser_len_scalar(&p.s_bar_nu);
    bytes += ser_len_scalar(&p.s_r);
    bytes += ser_len_scalar(&p.s_e);
    bytes += ser_len_scalar_vec(&p.s_xi);
    bytes += ser_len_scalar(&p.s_eta);
    bytes += ser_len_scalar(&p.s_prod);
    bytes += ser_len_scalar(&p.s_prod_prime);
    bytes += ser_len_point(&p.prod_com);
    bytes
}

fn size_req_fischlin(credreqfischlin: &CredReqFischlin) -> usize {
    // Statement part: same as Fiat-Shamir request
    let mut bytes = 0usize;

    bytes += ser_len_point(&credreqfischlin.saga_pres.C_A);
    bytes += ser_len_point(&credreqfischlin.saga_pres.T);
    bytes += ser_len_point_vec(&credreqfischlin.C_j_vec);
    bytes += ser_len_point(&credreqfischlin.bar_X0);
    bytes += ser_len_point(&credreqfischlin.bar_Z0);
    bytes += ser_len_point(&credreqfischlin.C_attr);

    // Fischlin proof part
    let p = &credreqfischlin.nizk;

    // commitments included once
    bytes += ser_len_point(&p.prod_com);
    bytes += ser_len_point(&p.com);

    // sum over all parallel rounds
    for r in p.rounds.iter() {
        bytes += ser_len_scalar(&r.c);

        bytes += ser_len_scalar(&r.s_s);
        bytes += ser_len_scalar_vec(&r.s_attrs);
        bytes += ser_len_scalar_vec(&r.s_xi_prime);
        bytes += ser_len_scalar(&r.s_bar_x0);
        bytes += ser_len_scalar(&r.s_bar_nu);
        bytes += ser_len_scalar(&r.s_r);
        bytes += ser_len_scalar(&r.s_e);
        bytes += ser_len_scalar_vec(&r.s_xi);

        bytes += ser_len_scalar(&r.s_eta);
        bytes += ser_len_scalar(&r.s_zeta);

        bytes += ser_len_scalar(&r.s_prod);
        bytes += ser_len_scalar(&r.s_prod_prime);
    }

    bytes
}

fn size_blind(blind: &BlindCred) -> usize {
    // bar_U, bar_V, IssProof { c, s_e, s_u, s_prod }
    let mut bytes = 0usize;
    bytes += ser_len_point(&blind.bar_U);
    bytes += ser_len_point(&blind.bar_V);
    bytes += ser_len_scalar(&blind.nizk.c);
    bytes += ser_len_scalar(&blind.nizk.s_e);
    bytes += ser_len_scalar(&blind.nizk.s_u);
    bytes += ser_len_scalar(&blind.nizk.s_prod);
    bytes
}
fn size_credential(cred: &Credential) -> usize {
    // U, V, attrs[]
    ser_len_point(&cred.U) + ser_len_point(&cred.V) //+ ser_len_scalar_vec(&cred.attrs)
}
fn size_presentation(p: &Presentation) -> usize {
    // tilde_U, Z, C_v, C_j_vec + ShowProof { c1,c2, s_tilde_gamma, s_attrs[], s_gamma_js[], s2 }
    let mut bytes = 0usize;
    bytes += ser_len_point(&p.tilde_U);
    bytes += ser_len_point(&p.Z);
    bytes += ser_len_point(&p.C_v);
    bytes += ser_len_point_vec(&p.C_j_vec);
    bytes += ser_len_scalar(&p.nizk.c1);
    bytes += ser_len_scalar(&p.nizk.c2);
    bytes += ser_len_scalar(&p.nizk.s_tilde_gamma);
    bytes += ser_len_scalar_vec(&p.nizk.s_attrs);
    bytes += ser_len_scalar_vec(&p.nizk.s_gamma_js);
    bytes += ser_len_scalar(&p.nizk.s2);
    bytes
}

// ---------- stats helpers ----------
fn mean_std_ms(samples_ns: &[u128]) -> (f64, f64) {
    if samples_ns.is_empty() {
        return (0.0, 0.0);
    }
    let n = samples_ns.len() as f64;
    let mean_ns = samples_ns.iter().copied().map(|x| x as f64).sum::<f64>() / n;
    let var_ns = samples_ns
        .iter()
        .map(|&x| {
            let dx = (x as f64) - mean_ns;
            dx * dx
        })
        .sum::<f64>()
        / n;
    let std_ns = var_ns.sqrt();
    (mean_ns / 1e6, std_ns / 1e6) // to ms
}

fn rand_attrs(rng: &mut StdRng, n: usize) -> Vec<Scalar> {
    (0..n).map(|_| Scalar::rand(rng)).collect()
}

// ---------- The benchmark proper ----------
fn bench_for_n_fiat_shamir(n: usize, rounds: usize, seed: u64) -> anyhow::Result<()> {
    // Collect timings
    let mut t_setup = vec![];
    let mut t_issuerkg = vec![];
    let mut t_verifierkg = vec![];
    let mut t_recv1 = vec![];
    let mut t_issue = vec![];
    let mut t_recv2 = vec![];
    let mut t_show = vec![];
    let mut t_verify = vec![];

    // Sizes — accumulate and average
    let mut bytes_tau = 0usize;
    let mut bytes_present_tuple = 0usize; // (C_A,T,C_j_vec)
    let mut bytes_credreq = 0usize;
    let mut bytes_req = 0usize;
    let mut bytes_blind = 0usize;
    let mut bytes_cred = 0usize;
    let mut bytes_pres = 0usize;

    // let mut rng = StdRng::seed_from_u64(seed ^ (n as u64 * 0x9E3779B97F4A7C15));
    // Option A: explicit wrapping_mul (recommended)
    let mix = (n as u64).wrapping_mul(0x9E3779B97F4A7C15);
    let mut rng = StdRng::seed_from_u64(seed ^ mix);

    // Option B: do it in u128 and truncate (equivalent to wrapping)
    let mix = (((n as u128) * 0x9E3779B97F4A7C15u128) as u64);
    let mut rng = StdRng::seed_from_u64(seed ^ mix);

    for _round in 0..rounds {
        // Setup
        let t0 = Instant::now();
        let pp = akvac_setup(&mut rng, n);
        t_setup.push(t0.elapsed().as_nanos());

        // Issuer + Verifier keygen
        let t0 = Instant::now();
        let (isk, ipk) = issuer_keygen(&mut rng, &pp);
        t_issuerkg.push(t0.elapsed().as_nanos());

        let t0 = Instant::now();
        let (vsk, vpk) = verifier_keygen(&mut rng, &pp, &isk, &ipk)?;
        t_verifierkg.push(t0.elapsed().as_nanos());

        // Artifact: tau size (saga MAC)
        let tau_size = size_saga_sig(&vpk.tau);
        bytes_tau += tau_size;

        // Prepare attrs
        let attrs = rand_attrs(&mut rng, n);

        // receive_cred_1
        let t0 = Instant::now();
        let (state, cred_req) = receive_cred_1_fiat_shamir(&mut rng, &pp, &ipk, &vpk, &attrs)?;
        t_recv1.push(t0.elapsed().as_nanos());

        // artifact sizes from receive_cred_1:
        // bytes_present_tuple += size_saga_present_tuple(&cred_req.saga_pres, &cred_req.C_j_vec);
        // bytes_req += size_req(&cred_req);

        // size creq
        bytes_credreq += size_req(&cred_req);

        // issue_cred
        let t0 = Instant::now();
        let blind = issue_cred_fiatshamir(&mut rng, &pp, &isk, &ipk, &cred_req)?;
        t_issue.push(t0.elapsed().as_nanos());

        bytes_blind += size_blind(&blind);

        // receive_cred_2
        let t0 = Instant::now();
        let cred = receive_cred_2(
            &pp,
            &ipk,
            &state,
            &blind,
            &cred_req.bar_X0,
            &cred_req.bar_Z0,
            &cred_req.C_attr,
        )?;
        t_recv2.push(t0.elapsed().as_nanos());

        bytes_cred += size_credential(&cred);

        // show_cred
        let pres_ctx = b"bench-context";
        let t0 = Instant::now();
        let pres = show_cred(&mut rng, &pp, &ipk, &vpk, &cred, pres_ctx);
        t_show.push(t0.elapsed().as_nanos());

        bytes_pres += size_presentation(&pres);

        // verify
        let t0 = Instant::now();
        let ok = verify_cred_show(&pp, &vsk, &vpk, &pres, pres_ctx);
        t_verify.push(t0.elapsed().as_nanos());
        assert!(ok, "verification failed in benchmark");
    }

    // Compute stats
    let (_setup_mean, _setup_std) = mean_std_ms(&t_setup);
    let (_ikg_mean, _ikg_std) = mean_std_ms(&t_issuerkg);
    let (_vkg_mean, _vkg_std) = mean_std_ms(&t_verifierkg);
    let (r1_mean, r1_std) = mean_std_ms(&t_recv1);
    let (iss_mean, iss_std) = mean_std_ms(&t_issue);
    let (r2_mean, r2_std) = mean_std_ms(&t_recv2);
    let (show_mean, show_std) = mean_std_ms(&t_show);
    let (ver_mean, ver_std) = mean_std_ms(&t_verify);

    let r = rounds as f64;
    let _avg_tau = (bytes_tau as f64 / r).round() as usize;
    // Option A (if you still have both counters):
    //     let avg_credreq = (((bytes_present_tuple + bytes_req) as f64) / r).round() as usize;
    // Option B (if you switched to a single counter bytes_credreq):
    let avg_credreq = (bytes_credreq as f64 / r).round() as usize;
    let avg_blind = (bytes_blind as f64 / r).round() as usize;
    let avg_cred = (bytes_cred as f64 / r).round() as usize;
    let avg_pres = (bytes_pres as f64 / r).round() as usize;

    println!(
        "{}",
        format_paper_table_row(
            n,
            (r1_mean, r1_std),
            (iss_mean, iss_std),
            (r2_mean, r2_std),
            avg_credreq,
            avg_blind,
            avg_cred,
            (show_mean, show_std),
            (ver_mean, ver_std),
            avg_pres,
        )
    );

    Ok(())
}

fn bench_for_n_fischlin(
    n: usize,
    rounds: usize,
    seed: u64,
    nizkctx: &[u8],
    R_par: usize,
    W_work: u64,
) -> anyhow::Result<()> {
    // Collect timings
    let mut t_setup = vec![];
    let mut t_issuerkg = vec![];
    let mut t_verifierkg = vec![];
    let mut t_recv1 = vec![];
    let mut t_issue = vec![];
    let mut t_recv2 = vec![];
    let mut t_show = vec![];
    let mut t_verify = vec![];

    // Sizes — accumulate and average
    let mut bytes_tau = 0usize;
    let mut bytes_present_tuple = 0usize; // (C_A,T,C_j_vec)
    let mut bytes_credreq_fischlin = 0usize;
    let mut bytes_req = 0usize;
    let mut bytes_blind = 0usize;
    let mut bytes_cred = 0usize;
    let mut bytes_pres = 0usize;

    // let mut rng = StdRng::seed_from_u64(seed ^ (n as u64 * 0x9E3779B97F4A7C15));
    // Option A: explicit wrapping_mul (recommended)
    let mix = (n as u64).wrapping_mul(0x9E3779B97F4A7C15);
    let mut rng = StdRng::seed_from_u64(seed ^ mix);

    // Option B: do it in u128 and truncate (equivalent to wrapping)
    let mix = (((n as u128) * 0x9E3779B97F4A7C15u128) as u64);
    let mut rng = StdRng::seed_from_u64(seed ^ mix);

    for _round in 0..rounds {
        // Setup
        let t0 = Instant::now();
        let pp = akvac_setup(&mut rng, n);
        t_setup.push(t0.elapsed().as_nanos());

        // Issuer + Verifier keygen
        let t0 = Instant::now();
        let (isk, ipk) = issuer_keygen(&mut rng, &pp);
        t_issuerkg.push(t0.elapsed().as_nanos());

        let t0 = Instant::now();
        let (vsk, vpk) = verifier_keygen(&mut rng, &pp, &isk, &ipk)?;
        t_verifierkg.push(t0.elapsed().as_nanos());

        // Artifact: tau size (saga MAC)
        let tau_size = size_saga_sig(&vpk.tau);
        bytes_tau += tau_size;

        // Prepare attrs
        let attrs = rand_attrs(&mut rng, n);

        // receive_cred_1
        let t0 = Instant::now();
        // let (state, cred_req) = receive_cred_1_fiat_shamir(&mut rng, &pp, &ipk, &vpk, &attrs)?;
        let (state, cred_req_fischlin) =
            receive_cred_1_fischlin(&mut rng, &pp, &ipk, &vpk, &attrs, nizkctx, R_par, W_work)?;
        t_recv1.push(t0.elapsed().as_nanos());

        // artifact sizes from receive_cred_1:
        // bytes_present_tuple += size_saga_present_tuple(&cred_req.saga_pres, &cred_req.C_j_vec);
        // bytes_req += size_req(&cred_req);

        // size creq
        bytes_credreq_fischlin += size_req_fischlin(&cred_req_fischlin);

        // issue_cred
        let t0 = Instant::now();
        let blind = issue_cred_fischlin(
            &mut rng,
            &pp,
            &isk,
            &ipk,
            &cred_req_fischlin,
            nizkctx,
            W_work,
        )?;
        t_issue.push(t0.elapsed().as_nanos());

        bytes_blind += size_blind(&blind);

        // receive_cred_2
        let t0 = Instant::now();
        let cred = receive_cred_2(
            &pp,
            &ipk,
            &state,
            &blind,
            &cred_req_fischlin.bar_X0,
            &cred_req_fischlin.bar_Z0,
            &cred_req_fischlin.C_attr,
        )?;
        t_recv2.push(t0.elapsed().as_nanos());

        bytes_cred += size_credential(&cred);

        // show_cred
        let pres_ctx = b"bench-context";
        let t0 = Instant::now();
        let pres = show_cred(&mut rng, &pp, &ipk, &vpk, &cred, pres_ctx);
        t_show.push(t0.elapsed().as_nanos());

        bytes_pres += size_presentation(&pres);

        // verify
        let t0 = Instant::now();
        let ok = verify_cred_show(&pp, &vsk, &vpk, &pres, pres_ctx);
        t_verify.push(t0.elapsed().as_nanos());
        assert!(ok, "verification failed in benchmark");
    }

    // Compute stats
    let (_setup_mean, _setup_std) = mean_std_ms(&t_setup);
    let (_ikg_mean, _ikg_std) = mean_std_ms(&t_issuerkg);
    let (_vkg_mean, _vkg_std) = mean_std_ms(&t_verifierkg);
    let (r1_mean, r1_std) = mean_std_ms(&t_recv1);
    let (iss_mean, iss_std) = mean_std_ms(&t_issue);
    let (r2_mean, r2_std) = mean_std_ms(&t_recv2);
    let (show_mean, show_std) = mean_std_ms(&t_show);
    let (ver_mean, ver_std) = mean_std_ms(&t_verify);

    let r = rounds as f64;
    let _avg_tau = (bytes_tau as f64 / r).round() as usize;
    // Option A (if you still have both counters):
    //     let avg_credreq = (((bytes_present_tuple + bytes_req) as f64) / r).round() as usize;
    // Option B (if you switched to a single counter bytes_credreq):
    let avg_credreq = (bytes_credreq_fischlin as f64 / r).round() as usize;
    let avg_blind = (bytes_blind as f64 / r).round() as usize;
    let avg_cred = (bytes_cred as f64 / r).round() as usize;
    let avg_pres = (bytes_pres as f64 / r).round() as usize;

    println!(
        "{}",
        format_paper_table_row(
            n,
            (r1_mean, r1_std),
            (iss_mean, iss_std),
            (r2_mean, r2_std),
            avg_credreq,
            avg_blind,
            avg_cred,
            (show_mean, show_std),
            (ver_mean, ver_std),
            avg_pres,
        )
    );

    Ok(())
}

fn main() -> anyhow::Result<()> {
    let rounds = env_or_default_rounds();
    let seed = env_or_default_seed();
    let ns = env_or_default_attrs();
    let is_fischlin = env_or_default_is_fischlin() == 1;

    println!("# AKVAC Benchmark");
    println!();
    println!("Rounds: {}  |  Seed: {}", rounds, seed);

    if is_fischlin {
        let W_work = env_or_default_fischlin_W();
        let R_par = fischlin_r_par_from_w(W_work); // here: calculate R_par, so that R_par = 128 / log2(W_work)

        println!("Mode: **FISCHLIN** (`W_work = {W_work}`, `R_par = {R_par}`)");
        println!();
        println!("{PAPER_TABLE_HEADER}");
        println!("{PAPER_TABLE_DIVIDER}");

        let nizkctx: &[u8] = b"AKVAC-REQ";

        for &n in &ns {
            bench_for_n_fischlin(n, rounds, seed, &nizkctx, R_par, W_work)?;
        }
    } else {
        println!("Mode: **FIAT-SHAMIR**");
        println!();
        println!("{PAPER_TABLE_HEADER}");
        println!("{PAPER_TABLE_DIVIDER}");

        for &n in &ns {
            bench_for_n_fiat_shamir(n, rounds, seed)?;
        }
    }

    Ok(())
}

fn fischlin_r_par_from_w(W_work: u64) -> usize {
    /*
    If you do 128 / log2(W_work) with integer division, you get floor.
    Example: W_work=64 → log2=6 → 128/6 = 21 (floor) → soundness ≈ 2^{-126} not 2^{-128}.
    Ceil gives 22 → soundness ≥ 2^{-132}
    */
    assert!(W_work >= 2, "W_work must be >= 2");
    assert!(
        W_work.is_power_of_two(),
        "W_work must be a power of two (e.g., 4, 8, 16, 32, 64, 128)"
    );

    let k = W_work.trailing_zeros() as usize; // log2(W_work)

    // R_par = ceil(128 / k)
    (128 + k - 1) / k
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paper_table_header_matches_expected_results() {
        assert_eq!(
            PAPER_TABLE_HEADER,
            "| n | Obt1 [ms] | Iss [ms] | Obt2 [ms] | creq [KiB] | bcred [KiB] | cred [KiB] | Present [ms] | VfPres [ms] | pres [KiB] |"
        );
    }

    #[test]
    fn paper_table_row_uses_expected_column_order() {
        assert_eq!(
            format_paper_table_row(
                4,
                (1.0, 0.1),
                (2.0, 0.2),
                (3.0, 0.3),
                1024,
                2048,
                3072,
                (4.0, 0.4),
                (5.0, 0.5),
                4096,
            ),
            "| 4 | 1.00 ± 0.10 | 2.00 ± 0.20 | 3.00 ± 0.30 | 1.0 | 2.0 | 3.0 | 4.00 ± 0.40 | 5.00 ± 0.50 | 4.0 |"
        );
    }

    #[test]
    fn parses_direct_attribute_counts() {
        assert_eq!(parse_bench_attrs(Some("4,8,32,64")), vec![4, 8, 32, 64]);
    }

    #[test]
    fn trims_attribute_count_whitespace() {
        assert_eq!(
            parse_bench_attrs(Some(" 4, 8 , 32,64 ")),
            vec![4, 8, 32, 64]
        );
    }

    #[test]
    fn ignores_invalid_attribute_counts_and_zero() {
        assert_eq!(parse_bench_attrs(Some("invalid,4,0,-1,8")), vec![4, 8]);
    }

    #[test]
    fn falls_back_when_no_positive_attribute_count_remains() {
        assert_eq!(parse_bench_attrs(Some("invalid,0,-1")), DEFAULT_ATTRS);
        assert_eq!(parse_bench_attrs(None), DEFAULT_ATTRS);
    }
}
