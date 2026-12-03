import Mathlib.Data.Nat.Digits.Div
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# A prime on every decimal digit-addition orbit starting below or at 10²⁸, away from multiples of three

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

namespace A113604

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def f (n : ℕ) := n + (Nat.digits 10 n).sum

-- The two power-of-ten windows follow Wong and Alekseyev's constriction argument.
-- https://mathoverflow.net/a/516539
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

private abbrev P : ℕ := 10^28
private abbrev Q : ℕ := 10^5
private def H (t : ℕ) := t+2+(Nat.digits 10 t).sum
private def hits : ℕ → ℕ → Bool
  | 0,t => decide (t=911)
  | k+1,t => if t=911 then true else if t<911 then hits k (H t) else false

private theorem hit_sound {s t : ℕ} (hh : hits s t = true) :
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
        unfold f H
        rw [Nat.add_assoc P Q t, h1, h2]
        omega
      obtain ⟨j,hj⟩ := ih (by simpa [hits,he,ht] using hh)
      exact ⟨j+1, by simpa [Function.iterate_succ_apply,hf] using hj⟩
    · simp [hits,he,ht] at hh

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem small : ∀ t : Fin 46, ¬3 ∣ (2+t.val) → hits 65 t.val = true := by decide

-- The binary modular exponentiation and Lucas certificate verifier are reused from
-- lefttosolve2/open-math-agents, proofs/arxiv-1804.07104.R1.H2.lean (Apache 2.0).
namespace Erdos473CompactPratt

def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | k+1, e =>
    if e=0 then 1%m else
    ((residue m a k (e/2))^2 * (if e%2=1 then a else 1))%m

theorem cast_residue (m a : ℕ) : ∀ k e, e<2^k →
    (residue m a k e : ZMod m) = (a : ZMod m)^e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e=0 := by simpa using he
    simp [residue,hz,ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e/2 < 2^k := by omega
    by_cases hz : e=0
    · simp [residue,hz,ZMod.natCast_mod]
    rw [residue,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ hd,← pow_mul]
    by_cases h : e%2=1
    · rw [if_pos h,← pow_succ,show e/2*2+1=e by omega]
    · rw [if_neg h,Nat.cast_one,mul_one,show e/2*2=e by omega]

theorem certify (p a : ℕ) (fs : List ℕ) (hprod : fs.prod = p-1)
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

lemma eachCons {P : ℕ → Prop} {x : ℕ} {xs : List ℕ} (h : P x ∧ ∀ y ∈ xs, P y) :
    ∀ y ∈ x::xs, P y := List.forall_mem_cons.mpr h

end Erdos473CompactPratt
private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_151 : Nat.Prime 151 := by norm_num

private theorem prime_6011 : Nat.Prime 6011 := by norm_num

private theorem prime_1327 : Nat.Prime 1327 := by norm_num

private theorem prime_23887 : Nat.Prime 23887 := by
  apply Erdos473CompactPratt.certify 23887 3 [2, 3, 3, 1327] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_1327

private theorem prime_95549 : Nat.Prime 95549 := by
  apply Erdos473CompactPratt.certify 95549 2 [2, 2, 23887] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_23887

private theorem prime_179 : Nat.Prime 179 := by norm_num

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_701 : Nat.Prime 701 := by norm_num

private theorem prime_152819 : Nat.Prime 152819 := by
  apply Erdos473CompactPratt.certify 152819 2 [2, 109, 701] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> first | exact prime_2 | exact prime_109 | exact prime_701

private theorem prime_2750743 : Nat.Prime 2750743 := by
  apply Erdos473CompactPratt.certify 2750743 5 [2, 3, 3, 152819] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_152819

private theorem prime_32497277803 : Nat.Prime 32497277803 := by
  apply Erdos473CompactPratt.certify 32497277803 2 [2, 3, 11, 179, 2750743] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_11 | exact prime_179 | exact prime_2750743

private theorem prime_2079825779393 : Nat.Prime 2079825779393 := by
  apply Erdos473CompactPratt.certify 2079825779393 3 [2, 2, 2, 2, 2, 2, 32497277803] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_32497277803

private theorem prime_333333333333333333333336697 : Nat.Prime 333333333333333333333336697 := by
  apply Erdos473CompactPratt.certify 333333333333333333333336697 5 [2, 2, 2, 3, 7, 11, 151, 6011, 95549, 2079825779393] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_11 | exact prime_151 | exact prime_6011 | exact prime_95549 | exact prime_2079825779393

private theorem prime_10000000000000000000000100911 : Nat.Prime 10000000000000000000000100911 := by
  apply Erdos473CompactPratt.certify 10000000000000000000000100911 15 [2, 3, 5, 333333333333333333333336697] (by decide) ?_ (by decide) (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_333333333333333333333336697

theorem bounded_prime_hit {n : ℕ} (hn : 0<n) (hle : n≤10^28) (h3 : ¬3∣n) :
    ∃ j, (f^[j] n).Prime := by
  obtain ⟨i, hi, hi'⟩ := cross (lo:=0) (hi:=P) (w:=9*28) (by decide) hn (Nat.zero_le n)
    (fun x _ hx => Nat.add_le_add_left (bounded hx) x) hle
  let x := f^[i] n
  have hpos : 0<x := lt_of_lt_of_le (by decide : 0<P) hi
  obtain ⟨j, hj, hj'⟩ := cross (lo:=P) (hi:=P+Q) (w:=46) (n:=x) (by decide) hpos hi
    (fun y hy hy' => by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
      have ht : t<Q := by omega
      have h1 := shift (k:=28) (n:=t) (by norm_num [Q] at ht; omega)
      have h2 := bounded (k:=5) ht
      unfold f; rw [h1]; omega)
    (by
      dsimp [x]
      have hQ : 9*28 ≤ Q := by decide
      omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
  have lt46 : t<46 := by omega
  have hneg : ¬3 ∣ f^[j] x := fun h => h3 ((inv n i).mp ((inv x j).mp h))
  rw [ht] at hneg
  have ht3 : ¬3 ∣ 2+t := by dsimp [P,Q] at hneg; omega
  obtain ⟨k,hk⟩ := hit_sound (small ⟨t,lt46⟩ ht3)
  refine ⟨k+(j+i), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, show f^[i] n=x from rfl, ht, hk]
  exact prime_10000000000000000000000100911

#print axioms bounded_prime_hit
end A113604
