mod beam_eraser;
mod compress_eraser;
mod curve_audit;
mod dag_sweep;
mod ec_setcover;
mod g4_eraser;
mod padic_eraser;
mod ptf_wht;
mod push9_miner;
mod secp;
mod shadow_eraser;
mod toy_eraser;

use std::env;
use std::process;

fn print_usage() {
    eprintln!("rhofloor-miner — 32-Core secp256k1 Witness & Certificate Miner");
    eprintln!();
    eprintln!("USAGE:");
    eprintln!("  rhofloor-miner ptf-wht [--m 18] [--d 8] [--offset 0] [--iters 300] [--margin 1.0] [--out PATH] [--threads T]");
    eprintln!("  rhofloor-miner ec-setcover [--pool 4096] [--out-dir DIR] [--threads T] [--no-5var]");
    eprintln!("  rhofloor-miner dag-sweep [--out PATH] [--max-b-u2 40] [--max-b-b2 20]");
    eprintln!("  rhofloor-miner toy-eraser [--out PATH] [--no-out] [--threads T] [--rand-seeds 16] [--skeleton-trials 50]");
    eprintln!("  rhofloor-miner padic-eraser [--out PATH] [--no-out] [--threads T] [--rand-seeds 32] [--min-b 5] [--max-b 10]");
    eprintln!("  rhofloor-miner curve-audit [--out PATH] [--no-out] [--threads T] [--trial-limit 1000000] [--p1-b1 250000] [--rho-iters 1500000] [--rho-seeds 8]");
    eprintln!("  rhofloor-miner shadow-eraser [--out PATH] [--no-out] [--threads T] [--rand-seeds 8] [--min-b 5] [--max-b 9] [--nmf-max-b 7] [--ext-curve-max-b 14]");
    eprintln!("  rhofloor-miner compress-eraser [--out PATH] [--no-out] [--threads T] [--rand-seeds 8] [--min-b 5] [--max-b 10] [--mps-max-b 11] [--tpp-max-b 8] [--tpp-restarts 64]");
    eprintln!("  rhofloor-miner beam-eraser [--out PATH] [--no-out] [--threads T] [--trials 16] [--s-max 8] [--max-m 64]");
    eprintln!("  rhofloor-miner g4-eraser [--out PATH] [--no-out] [--threads T] [--trials 16] [--node-budget 512] [--max-m 64]");
    eprintln!("  rhofloor-miner push9-miner [--out PATH] [--no-out] [--threads T] [--max-b-u2 30] [--max-b-b2 14] [--deep-low18]");
}

fn parse_ptf_wht(args: &[String]) {
    let mut cfg = ptf_wht::PtfWhtConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--m" => {
                i += 1;
                cfg.m = args[i].parse().expect("invalid --m");
            }
            "--d" => {
                i += 1;
                cfg.d = args[i].parse().expect("invalid --d");
            }
            "--offset" => {
                i += 1;
                cfg.offset = args[i].parse().expect("invalid --offset");
            }
            "--iters" => {
                i += 1;
                cfg.iters = args[i].parse().expect("invalid --iters");
            }
            "--margin" => {
                i += 1;
                cfg.margin = args[i].parse().expect("invalid --margin");
            }
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            other => {
                eprintln!("Unknown argument for ptf-wht: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let res = ptf_wht::run_ptf_wht(&cfg);
    ptf_wht::print_ptf_report(&res);
    if !res.verified {
        process::exit(1);
    }
}

fn parse_ec_setcover(args: &[String]) {
    let mut cfg = ec_setcover::EcSetCoverConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--pool" => {
                i += 1;
                cfg.pool_size = args[i].parse().expect("invalid --pool");
            }
            "--out-dir" => {
                i += 1;
                cfg.out_dir = Some(args[i].clone());
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--no-5var" => {
                cfg.run_5var = false;
            }
            other => {
                eprintln!("Unknown argument for ec-setcover: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = ec_setcover::run_ec_setcover(&cfg);
    if !rep.pool_verified || rep.targets.iter().any(|t| !t.tree_verified || t.uncovered_after != 0) {
        eprintln!("ERROR: some witness target failed verification or had uncovered constraints!");
        process::exit(1);
    }
}

fn parse_dag_sweep(args: &[String]) {
    let mut cfg = dag_sweep::DagSweepConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--max-b-u2" => {
                i += 1;
                cfg.max_b_u2 = args[i].parse().expect("invalid --max-b-u2");
            }
            "--max-b-b2" => {
                i += 1;
                cfg.max_b_b2 = args[i].parse().expect("invalid --max-b-b2");
            }
            other => {
                eprintln!("Unknown argument for dag-sweep: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = dag_sweep::run_dag_sweep(&cfg);
    dag_sweep::print_dag_sweep_report(&rep);
}

fn parse_toy_eraser(args: &[String]) {
    let mut cfg = toy_eraser::ToyEraserConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--rand-seeds" => {
                i += 1;
                cfg.rand_seeds = args[i].parse().expect("invalid --rand-seeds");
            }
            "--skeleton-trials" => {
                i += 1;
                cfg.skeleton_trials = args[i].parse().expect("invalid --skeleton-trials");
            }
            other => {
                eprintln!("Unknown argument for toy-eraser: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = toy_eraser::run_toy_eraser(&cfg);
    toy_eraser::print_toy_eraser_report(&rep);
}

fn parse_padic_eraser(args: &[String]) {
    let mut cfg = padic_eraser::PadicEraserConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--rand-seeds" => {
                i += 1;
                cfg.rand_seeds = args[i].parse().expect("invalid --rand-seeds");
            }
            "--min-b" => {
                i += 1;
                cfg.min_b = args[i].parse().expect("invalid --min-b");
            }
            "--max-b" => {
                i += 1;
                cfg.max_b = args[i].parse().expect("invalid --max-b");
            }
            other => {
                eprintln!("Unknown argument for padic-eraser: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = padic_eraser::run_padic_eraser(&cfg);
    padic_eraser::print_padic_eraser_report(&rep);
}

fn parse_curve_audit(args: &[String]) {
    let mut cfg = curve_audit::CurveAuditConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--trial-limit" => {
                i += 1;
                cfg.trial_limit = args[i].parse().expect("invalid --trial-limit");
            }
            "--p1-b1" => {
                i += 1;
                cfg.p1_b1 = args[i].parse().expect("invalid --p1-b1");
            }
            "--rho-iters" => {
                i += 1;
                cfg.rho_iters_per_seed = args[i].parse().expect("invalid --rho-iters");
            }
            "--rho-seeds" => {
                i += 1;
                cfg.rho_seeds = args[i].parse().expect("invalid --rho-seeds");
            }
            "--mov-limit" => {
                i += 1;
                cfg.mov_scan_limit = args[i].parse().expect("invalid --mov-limit");
            }
            other => {
                eprintln!("Unknown argument for curve-audit: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = curve_audit::run_curve_audit(&cfg);
    curve_audit::print_curve_audit_report(&rep);
}

fn parse_shadow_eraser(args: &[String]) {
    let mut cfg = shadow_eraser::ShadowEraserConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--rand-seeds" => {
                i += 1;
                cfg.rand_seeds = args[i].parse().expect("invalid --rand-seeds");
            }
            "--min-b" => {
                i += 1;
                cfg.min_b = args[i].parse().expect("invalid --min-b");
            }
            "--max-b" => {
                i += 1;
                cfg.max_b = args[i].parse().expect("invalid --max-b");
            }
            "--nmf-max-b" => {
                i += 1;
                cfg.nmf_max_b = args[i].parse().expect("invalid --nmf-max-b");
            }
            "--nmf-restarts" => {
                i += 1;
                cfg.nmf_restarts = args[i].parse().expect("invalid --nmf-restarts");
            }
            "--nmf-iters" => {
                i += 1;
                cfg.nmf_max_iters = args[i].parse().expect("invalid --nmf-iters");
            }
            "--ext-curve-max-b" => {
                i += 1;
                cfg.ext_curve_max_b = args[i].parse().expect("invalid --ext-curve-max-b");
            }
            other => {
                eprintln!("Unknown argument for shadow-eraser: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = shadow_eraser::run_shadow_eraser(&cfg);
    shadow_eraser::print_shadow_eraser_report(&rep);
}

fn parse_compress_eraser(args: &[String]) {
    let mut cfg = compress_eraser::CompressEraserConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--rand-seeds" => {
                i += 1;
                cfg.rand_seeds = args[i].parse().expect("invalid --rand-seeds");
            }
            "--min-b" => {
                i += 1;
                cfg.min_b = args[i].parse().expect("invalid --min-b");
            }
            "--max-b" => {
                i += 1;
                cfg.max_b = args[i].parse().expect("invalid --max-b");
            }
            "--mps-max-b" => {
                i += 1;
                cfg.mps_max_b = args[i].parse().expect("invalid --mps-max-b");
            }
            "--tpp-max-b" => {
                i += 1;
                cfg.tpp_max_b = args[i].parse().expect("invalid --tpp-max-b");
            }
            "--tpp-restarts" => {
                i += 1;
                cfg.tpp_restarts = args[i].parse().expect("invalid --tpp-restarts");
            }
            other => {
                eprintln!("Unknown argument for compress-eraser: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = compress_eraser::run_compress_eraser(&cfg);
    compress_eraser::print_compress_eraser_report(&rep);
}

fn parse_beam_eraser(args: &[String]) {
    let mut cfg = beam_eraser::BeamEraserConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--trials" => {
                i += 1;
                cfg.trials = args[i].parse().expect("invalid --trials");
            }
            "--s-max" => {
                i += 1;
                cfg.s_max = args[i].parse().expect("invalid --s-max");
            }
            "--max-m" => {
                i += 1;
                cfg.max_m = args[i].parse().expect("invalid --max-m");
            }
            other => {
                eprintln!("Unknown argument for beam-eraser: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = beam_eraser::run_beam_eraser(&cfg);
    beam_eraser::print_beam_eraser_report(&rep);
    if !rep.all_certs_verified || !rep.all_exhaustive_verified {
        eprintln!("ERROR: beam-eraser verification failed!");
        process::exit(1);
    }
}

fn parse_g4_eraser(args: &[String]) {
    let mut cfg = g4_eraser::G4EraserConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--trials" => {
                i += 1;
                cfg.trials = args[i].parse().expect("invalid --trials");
            }
            "--node-budget" => {
                i += 1;
                cfg.node_budget = args[i].parse().expect("invalid --node-budget");
            }
            "--max-m" => {
                i += 1;
                cfg.max_m = args[i].parse().expect("invalid --max-m");
            }
            other => {
                eprintln!("Unknown argument for g4-eraser: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = g4_eraser::run_g4_eraser(&cfg);
    g4_eraser::print_g4_eraser_report(&rep);
    if !rep.all_certs_verified || !rep.all_exhaustive_verified {
        eprintln!("ERROR: g4-eraser verification failed!");
        process::exit(1);
    }
}

fn parse_push9_miner(args: &[String]) {
    let mut cfg = push9_miner::Push9Config::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                cfg.out_path = Some(args[i].clone());
            }
            "--no-out" => {
                cfg.out_path = None;
            }
            "--threads" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--max-b-u2" => {
                i += 1;
                cfg.max_b_u2 = args[i].parse().expect("invalid --max-b-u2");
            }
            "--max-b-b2" => {
                i += 1;
                cfg.max_b_b2 = args[i].parse().expect("invalid --max-b-b2");
            }
            "--deep-low18" => {
                cfg.deep_low18 = true;
            }
            other => {
                eprintln!("Unknown argument for push9-miner: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    let rep = push9_miner::run_push9_miner(&cfg);
    push9_miner::print_push9_report(&rep);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(2);
    }
    match args[1].as_str() {
        "ptf-wht" => parse_ptf_wht(&args[2..]),
        "ec-setcover" => parse_ec_setcover(&args[2..]),
        "dag-sweep" => parse_dag_sweep(&args[2..]),
        "toy-eraser" => parse_toy_eraser(&args[2..]),
        "padic-eraser" => parse_padic_eraser(&args[2..]),
        "curve-audit" => parse_curve_audit(&args[2..]),
        "shadow-eraser" => parse_shadow_eraser(&args[2..]),
        "compress-eraser" => parse_compress_eraser(&args[2..]),
        "beam-eraser" => parse_beam_eraser(&args[2..]),
        "g4-eraser" => parse_g4_eraser(&args[2..]),
        "push9-miner" => parse_push9_miner(&args[2..]),
        "-h" | "--help" | "help" => print_usage(),
        other => {
            eprintln!("Unknown subcommand: {other}");
            print_usage();
            process::exit(2);
        }
    }
}
