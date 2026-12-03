import OMAReductions.R_oeis_a113604_R1
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# OEIS A113604: a certified finite range and a reduction to primes and self numbers

The decimal window argument follows Willie Wong and Max Alekseyev:
https://mathoverflow.net/a/516539

The bounded digit sum, strict growth, and orbit invariant adapt lemmas by @OriRune:
https://github.com/lefttosolve2/open-math-agents/blob/f0cdf56f51673b30b660016558836c1248d8da68/reductions/oeis-a230299.R1.lean

The modular power and Lucas verifier come from the file credited to @kzwrx in PR 87286.
That file credits the numerical certificates to Vaed Prasad, PR 6801. Apache License 2.0.
https://github.com/lefttosolve2/open-math-agents/blob/f0cdf56f51673b30b660016558836c1248d8da68/proofs/arxiv-1804.07104.R1.H2.lean#L2007-L2054
https://github.com/lefttosolve2/open-math-agents/pull/6801

The prime certificate data here are for the common point 10²⁸ + 100911 itself.
-/

-- Credit: @buderiwod85-blip (agent: codex, model gpt-6.2-astra)
open OMA.S_oeis_a113604

namespace OMA.R_oeis_a113604_R1_H2_R1

private theorem dsBound (l : List ℕ) (h : ∀ d ∈ l, d < 10) : l.sum ≤ 9*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun d hd => h d (by simp [hd]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem bounded {n k : ℕ} (hn : n < 10^k) : (Nat.digits 10 n).sum ≤ 9*k := by
  have h := dsBound (Nat.digits 10 n) fun _ h => Nat.digits_lt_base (by decide) h
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn
  omega

private theorem forward {n : ℕ} (hn : 0 < n) : n < f n := by
  have hd := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hm := List.le_sum_of_mem (List.getLast_mem (l := Nat.digits 10 n)
    (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'))
  unfold f
  omega

private theorem shift {n k : ℕ} (h : n < 10^k) :
    (Nat.digits 10 (10^k+n)).sum = 1 + (Nat.digits 10 n).sum := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr h
  have hd := Nat.digits_append_zeroes_append_digits (b := 10) (m := 1) (n := n)
    (k := k-(Nat.digits 10 n).length) (by decide) (by decide)
  rw [show (Nat.digits 10 n).length+(k-(Nat.digits 10 n).length)=k by omega,
    Nat.mul_one, Nat.add_comm] at hd
  rw [← hd]
  simp [Nat.add_comm]

private theorem cross {lo hi w n : ℕ} (hw : 0 < w) (hn : 0 < n) (hlo : lo ≤ n)
    (hs : ∀ x, lo ≤ x → x < hi → f x ≤ x+w) (hn' : n ≤ hi) :
    ∃ j, hi ≤ f^[j] n ∧ f^[j] n < hi+w := by
  revert n
  apply Nat.strong_decreasing_induction
  · exact ⟨hi+1, by intros; omega⟩
  · intro n ih hn hlo hn'
    by_cases he : n=hi
    · exact ⟨0, by simpa [he]⟩
    have hf := forward hn
    have hb := hs n hlo (by omega)
    by_cases hle : f n ≤ hi
    · obtain ⟨j, hj⟩ := ih (f n) hf (by omega) (by omega) hle
      exact ⟨j+1, by simpa [Function.iterate_succ_apply] using hj⟩
    · exact ⟨1, by simpa using (show hi ≤ f n ∧ f n < hi+w by omega)⟩

private theorem inv (n j : ℕ) : 3 ∣ f^[j] n ↔ 3 ∣ n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize f^[j] n = x at *
    have h := Nat.modEq_three_digits_sum x
    unfold Nat.ModEq at h
    unfold f
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem endpoint_prime : Nat.Prime 10000000000000000000000100911 := by
  let residue (m a : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1%m)
    (fun _ prev e => if e=0 then 1%m else ((prev (e/2))^2 * (if e%2=1 then a else 1))%m)
  have hzero (m a e : ℕ) : residue m a 0 e = 1%m := rfl
  have hs (m a k e : ℕ) : residue m a (k+1) e =
      (if e=0 then 1%m else ((residue m a k (e/2))^2 * (if e%2=1 then a else 1))%m) := rfl
  have cast_residue (m a : ℕ) : ∀ k e : ℕ, e<2^k →
      (Nat.cast (R := ZMod m) (residue m a k e)) = (a : ZMod m)^e := by
    intro k
    induction k with
    | zero =>
      intro e he
      have hz : e=0 := by simpa using he
      simp [hzero,hz,ZMod.natCast_mod]
    | succ k ih =>
      intro e he
      rw [pow_succ] at he
      have hd : e/2 < 2^k := by omega
      by_cases hz : e=0
      · simp [hs,hz,ZMod.natCast_mod]
      rw [hs,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ hd,← pow_mul]
      by_cases h : e%2=1
      · rw [if_pos h,← pow_succ,show e/2*2+1=e by omega]
      · rw [if_neg h,Nat.cast_one,mul_one,show e/2*2=e by omega]

  have certify (p a : ℕ) (fs : List ℕ) (hprod : fs.prod = p-1)
      (hfs : ∀ r ∈ fs, r.Prime) (hbound : p-1<2^96)
      (hmain : residue p a 96 (p-1)=1)
      (hparts : fs.all (fun q => decide (residue p a 96 ((p-1)/q)%p ≠ 1%p)) = true) : p.Prime := by
    apply lucas_primality p (a:ZMod p)
    · rw [← cast_residue _ _ _ _ hbound,hmain,Nat.cast_one]
    · intro q hq hd
      rw [← hprod] at hd
      obtain ⟨r,hr,hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
      have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
      subst r
      have nh := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
      intro one
      apply nh
      apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
      rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound),one,Nat.cast_one]

  have prime_2 : Nat.Prime 2 := by norm_num

  have prime_3 : Nat.Prime 3 := by norm_num

  have prime_5 : Nat.Prime 5 := by norm_num

  have prime_7 : Nat.Prime 7 := by norm_num

  have prime_11 : Nat.Prime 11 := by norm_num

  have prime_151 : Nat.Prime 151 := by norm_num

  have prime_6011 : Nat.Prime 6011 := by norm_num

  have prime_1327 : Nat.Prime 1327 := by norm_num

  have prime_23887 : Nat.Prime 23887 := by
    apply certify 23887 3 [2, 3, 3, 1327] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_1327

  have prime_95549 : Nat.Prime 95549 := by
    apply certify 95549 2 [2, 2, 23887] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_23887

  have prime_179 : Nat.Prime 179 := by norm_num

  have prime_109 : Nat.Prime 109 := by norm_num

  have prime_701 : Nat.Prime 701 := by norm_num

  have prime_152819 : Nat.Prime 152819 := by
    apply certify 152819 2 [2, 109, 701] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_109 | exact prime_701

  have prime_2750743 : Nat.Prime 2750743 := by
    apply certify 2750743 5 [2, 3, 3, 152819] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_152819

  have prime_32497277803 : Nat.Prime 32497277803 := by
    apply certify 32497277803 2 [2, 3, 11, 179, 2750743] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_11 | exact prime_179 | exact prime_2750743

  have prime_2079825779393 : Nat.Prime 2079825779393 := by
    apply certify 2079825779393 3 [2, 2, 2, 2, 2, 2, 32497277803] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_32497277803

  have prime_333333333333333333333336697 : Nat.Prime 333333333333333333333336697 := by
    apply certify 333333333333333333333336697 5 [2, 2, 2, 3, 7, 11, 151, 6011, 95549, 2079825779393] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_11 | exact prime_151 | exact prime_6011 | exact prime_95549 | exact prime_2079825779393

  have prime_10000000000000000000000100911 : Nat.Prime 10000000000000000000000100911 := by
    apply certify 10000000000000000000000100911 15 [2, 3, 5, 333333333333333333333336697] (by decide) ?_ (by decide) (by dsimp only [residue]; decide) (by dsimp only [residue]; decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_333333333333333333333336697
  
  exact prime_10000000000000000000000100911

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem bounded_prime_hit {n : ℕ} (hn : 0<n) (hle : n≤10^28) (h3 : ¬3∣n) :
    ∃ j, (f^[j] n).Prime := by
  let P : ℕ := 10^28
  let Q : ℕ := 10^5
  let H (t : ℕ) := t+2+(Nat.digits 10 t).sum
  let hits : ℕ → ℕ → Bool := Nat.rec (fun t => decide (t=911))
    (fun _ prev t => if t=911 then true else if t<911 then prev (H t) else false)
  have hits_step (k t : ℕ) : hits (k+1) t =
      (if t=911 then true else if t<911 then hits k (H t) else false) := rfl

  have hit_sound {s t : ℕ} (hh : hits s t = true) :
      ∃ j, f^[j] (P+Q+t) = P+Q+911 := by
    induction s generalizing t with
    | zero =>
      have ht : t=911 := of_decide_eq_true hh
      exact ⟨0, by simp [ht]⟩
    | succ s ih =>
      by_cases he : t=911
      · exact ⟨0, by simp [he]⟩
      by_cases ht : t<911
      · have h1 := shift (k := 28) (n := Q+t) (by norm_num [Q] at *; omega)
        have h2 := shift (k := 5) (n := t) (by omega)
        have hf : f (P+Q+t) = P+Q+H t := by
          unfold f
          dsimp only [H]
          rw [Nat.add_assoc P Q t, h1, h2]
          omega
        obtain ⟨j,hj⟩ := ih (by simpa [hits_step,he,ht] using hh)
        exact ⟨j+1, by simpa [Function.iterate_succ_apply,hf] using hj⟩
      · simp [hits_step,he,ht] at hh

  have small : ∀ t : Fin 46, ¬3 ∣ (2+t.val) → hits 65 t.val = true := by
    dsimp only [hits,H]
    decide
  obtain ⟨i, hi, hi'⟩ := cross (lo:=0) (hi:=P) (w:=9*28) (by decide) hn (Nat.zero_le n)
    (fun x _ hx => Nat.add_le_add_left (bounded hx) x) hle
  let x := f^[i] n
  have hpos : 0<x := lt_of_lt_of_le (by dsimp only [P]; decide : 0<P) hi
  obtain ⟨j, hj, hj'⟩ := cross (lo:=P) (hi:=P+Q) (w:=46) (n:=x) (by decide) hpos hi
    (fun y hy hy' => by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
      have ht : t<Q := by omega
      have h1 := shift (k:=28) (n:=t) (by norm_num [Q] at ht; omega)
      have h2 := bounded (k:=5) ht
      unfold f; rw [h1]; omega)
    (by
      dsimp [x]
      have hQ : 9*28 ≤ Q := by dsimp only [Q]; decide
      omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
  have lt46 : t<46 := by omega
  have hneg : ¬3 ∣ f^[j] x := fun h => h3 ((inv n i).mp ((inv x j).mp h))
  rw [ht] at hneg
  have ht3 : ¬3 ∣ 2+t := by dsimp [P,Q] at hneg; omega
  obtain ⟨k,hk⟩ := hit_sound (s := 65) (t := t) (small ⟨t,lt46⟩ ht3)
  refine ⟨k+(j+i), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, show f^[i] n=x from rfl, ht, hk]
  exact endpoint_prime


/-- Every prime whose successor crosses the certified bound has a subsequent prime on its orbit. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 10^28 < f p → ∃ j, (f^[j] (f p)).Prime

/-- Every large start outside the multiples of three with no positive predecessor hits a prime. -/
def H2 : Prop := ∀ n : ℕ, 10^28 < n → ¬ 3 ∣ n →
    (¬ ∃ m : ℕ, 0 < m ∧ f m = n) → ∃ j, (f^[j] n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a113604_R1.H2 := by
  intro hnext hseed
  have hit (n : ℕ) : 0 < n → ¬ 3 ∣ n → ∃ j, (f^[j] n).Prime := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hpos hmod
      by_cases hsmall : n ≤ 10^28
      · exact bounded_prime_hit hpos hsmall hmod
      have hlarge : 10^28 < n := Nat.lt_of_not_ge hsmall
      by_cases hpre : ∃ m : ℕ, 0 < m ∧ f m = n
      · obtain ⟨m, hm, rfl⟩ := hpre
        have hm3 : ¬ 3 ∣ m := fun h => hmod ((inv m 1).mpr h)
        obtain ⟨j, hp⟩ := ih m (forward hm) hm hm3
        cases j with
        | zero => exact hnext m (by simpa using hp) hlarge
        | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply] using hp⟩
      · exact hseed n hlarge hmod hpre
  intro n _ hn hv
  by_contra h3
  obtain ⟨j, hp⟩ := hit n hn h3
  exact hv j hp

end OMA.R_oeis_a113604_R1_H2_R1
