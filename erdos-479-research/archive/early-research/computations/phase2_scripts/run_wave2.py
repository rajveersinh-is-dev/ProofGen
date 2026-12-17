#!/usr/bin/env python3
"""Run Phase 2 Wave 2 focused OpenCode checks cleanly (max_workers=2, --standalone --auto, no tools)."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase2"
os.makedirs(OUT_DIR, exist_ok=True)

CTX = (
    "Do NOT invoke any tools (no bash/python/read/glob/grep). Respond concisely (under 55 lines) with complete mathematical rigor.\n"
    "Context: Erdős Problem 479, A(k) = {n > 0 : n | 2^n - k} for integer k != 1; omega_o(n) = #{p odd prime : p | n}.\n"
    "We formalized in Lean 4 (zero sorry):\n"
    "- A_le_one_infinite_iff: (A(k) cap {omega_o(n)<=1}).Infinite <-> k = 0 or k = -1 or exists a, k = 2^(2^a).\n"
    "- A_neg_one_omegaO_eq_infinite: forall r>=1, (A(-1) cap {omega_o(n)=r}).Infinite via 3^m * prod_{j=2}^r p_j (ord_{p_j}(2) = 2*3^j).\n"
    "- A_two_omegaO_eq_two_infinite: (A(2) cap {omega_o(n)=2}).Infinite via Aurifeuillean 2^(2l)+1 = L*R for primes l>=7, using !(25 | 2^(2l)+1).\n"
    "- finite_mem_A_of_primeFactors_sdiff_card_le_one: for k != 0, -1, 2^i (i>=0) and finite S, {n in A(k) : #(primeFactors(n)\\S) <= 1} is finite.\n"
    "- two_primes_gt_of_infinite_subset_A: for k not in {0,-1} union {2^i : i>=1}, infinite T subset A(k) has unbounded second-largest prime factor.\n"
    "- adjoin_squarefree_finset_iff & bypass_twelve_witness (4*23*1823 in A(12) while 4*p not in A(12) for all primes p !| 4).\n"
)

TASKS = [
    ("wave2_adversarial_a1_a2_a3.md", "opencode/tinsel-alpha-free",
     CTX + "\nROLE: Adversarial Mathematician. Try to BREAK the 6 formalized claims above! "
     "Check edge cases: k=1 (1=2^0), k=0, k=-1, k=2,4,8,16,-2,-4,-8, l=3 and l=5 in Aurifeuillean, q=2 not in S, c=0 in Track A3, and gcd(k,n)>1 in Track B. Report PASS or exact counterexample/gap."),
    ("wave2_referee_phase2.md", "opencode/iceman-free",
     CTX + "\nROLE: Independent Referee. Independently reconstruct and verify the proof logic of (1) A_le_one_infinite_iff, (2) A_two_omegaO_eq_two_infinite via 2^(2l)+1 = L*R (check 25 !| 4^l+1), and (3) finite_mem_A_of_primeFactors_sdiff_card_le_one. Verdict: APPROVED or REJECTED with reasons."),
    ("wave2_track_a2_open_cases.md", "opencode/subq-savant-1.4-free",
     CTX + "\nROLE: Bounded Support Specialist (Track A2). For k not in {0,-1} union {2^i : i>=1}, analyze A_{=2}(k) = {2^a*p^b*q^c in A(k)}. Show min(p,q)<=X implies finiteness by Track A3, derive the coupled system (2^{2^a q^c}==k mod p, 2^{2^a p^b}==k mod q), explain why sum_{p<=X} (log p)/p suggests heuristic infinitude yet Wieferich/coupled congruences block an unconditional proof."),
    ("wave2_track_c_recurrences.md", "opencode/flint-40b-free",
     CTX + "\nROLE: Recursive Invariant Researcher (Track C). Compare k=-1 (3^m), k=-2 (coupled n-1 | 2^n+1), k=2^i (n=ip), k=-2^i (Bang Phi_{2(n-i)}(2)), and Alekseyev's map n in A(c) => 2^r(2^n-1) in A(2^{2^r(c-1)}) (note c=1, r>=1 fails!). Prove structurally why known infinite constructions require k in {0,-1,+-2^i} or open prime-distribution hypotheses."),
    ("wave2_track_b_multiprime.md", "opencode/seaglass-alpha-free",
     CTX + "\nROLE: Multi-Prime Researcher (Track B). Analyze adjoin_squarefree_finset_iff vs general Q = prod p_j^{e_j} (with e_j >= 2 LTE/p-adic order constraints), explain strictly why 4 -> 4*23*1823 works for k=12 despite no 4*p, and pinpoint the exact distribution barrier blocking infinite repeatability."),
    ("wave2_literature_novelty.md", "opencode/nemotron-3.5-lightning-free",
     CTX + "\nROLE: Literature Auditor. Accurately separate prior literature (Erdos-Graham 1980, Novak/Kalmynin 2018, Excalibur Problem 323 for k=-2, Tang Dec 2025 note for k=2^i, mnn31/erdos-lean for k=-2^i, Beeger/Rotkiewicz/Schinzel 2-prime base-2 pseudoprimes, Alekseyev OEIS Wiki) from what is genuinely established/unified here without overclaiming novelty."),
]

def run_agent(item):
    fname, model, prompt = item
    t0 = time.time()
    out_path = os.path.join(OUT_DIR, fname)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(f"# {fname}\nModel: `{model}`\n\n")
        f.flush()
        try:
            r = subprocess.run(
                ["opencode", "run", "--standalone", "--auto", "-m", model, prompt],
                stdin=subprocess.DEVNULL,
                stdout=f,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=120,
            )
            dt = time.time() - t0
            rc = r.returncode
        except Exception as e:
            dt = time.time() - t0
            f.write(f"\n\n[ERROR/TIMEOUT after {dt:.1f}s]: {e}\n")
            rc = -1
    return fname, model, rc, round(dt, 1), os.path.getsize(out_path)

def main():
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        for res in ex.map(run_agent, TASKS):
            print(res, flush=True)

if __name__ == "__main__":
    main()
