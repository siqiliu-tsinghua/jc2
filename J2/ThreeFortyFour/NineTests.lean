module

public import J2.ThreeFortyFour.Singular
public import J2.TwoTwenty.Verify.Family

/-! # Univariate Bézout certificates for the three reductions of a ninth-order center -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour.Nine
open TwoTwenty TwoTwenty.Verify Check.Packed

private def minor (a b c : Expr) := minus (mul a c) (mul b b)
private def rest (b c d e : Expr) :=
  let u := mul (mul c d) e
  minus (merge u u) (merge (mul (mul b e) e) (mul (mul d d) d))

private def row (xs : List ℕ) := scalar (poly (fun i => xs[i]?.getD 0) xs.length)

private def combo (k : ℕ → Expr) (P Q R S : Expr) : Expr :=
  let x := minor (k 5) (k 6) (k 7)
  let y := minor (k 6) (k 7) (k 8)
  let u := merge (mul x (k 9)) (rest (k 5) (k 6) (k 7) (k 8))
  let v := rest (k 6) (k 7) (k 8) (k 9)
  minus (merge (merge (mul P (mul x y)) (mul Q (mul y u)))
    (merge (mul R (mul u v)) S)) (scalar (lit 1))

variable {E : Type*} [Field E] [CharP E 31] {m n : ℕ} {t : E} {σ : ℕ → E}
  {A B C D : Expr} {a b c d : E}

private theorem minor_ok (ha : Represents σ A a) (hb : Represents σ B b)
    (hc : Represents σ C c) : Represents σ (minor A B C) (pair a b c) :=
  (ha.times hc).sub (hb.times hb)

private theorem rest_ok (ha : Represents σ A a) (hb : Represents σ B b)
    (hc : Represents σ C c) (hd : Represents σ D d) :
    Represents σ (rest A B C D) (tail a b c d) :=
  let hh := (hb.times hc).times hd
  (hh.add hh).sub (((ha.times hd).times hd).add ((hc.times hc).times hc))

private def val (t : E) (xs : List ℕ) : E :=
  ∑ j ∈ Finset.range xs.length, ((xs[j]?.getD 0 : ℕ) : E)*t^j

private theorem row_ok (σ : ℕ → E) (xs : List ℕ) :
    Represents σ (row xs) (val (Check.value σ 2) xs) :=
  Represents.constant (poly_ok _ _ _)

private theorem contradiction {k : ℕ → Expr} {l : ℕ → E} {P Q R S : Expr}
    (hk : ∀ i, Represents σ (k i) (l i)) (h : Singular l)
    (hp : Represents σ P a) (hq : Represents σ Q b) (hr : Represents σ R c)
    (hs : Represents σ S 0) (hc : vanish 31 (combo k P Q R S) = true) : False := by
  have hx := minor_ok (hk 5) (hk 6) (hk 7)
  have hy := minor_ok (hk 6) (hk 7) (hk 8)
  have hu := (hx.times (hk 9)).add (rest_ok (hk 5) (hk 6) (hk 7) (hk 8))
  have hv := rest_ok (hk 6) (hk 7) (hk 8) (hk 9)
  have hn := (((hp.times (hx.times hy)).add (hq.times (hy.times hu))).add
    ((hr.times (hu.times hv)).add hs)).sub (Represents.constant (word_one _))
  have hz := hn.vanishes hc
  obtain ⟨f,g,j⟩ := h
  unfold triple at g j
  rw [f,g,j] at hz
  simp at hz

private theorem test_false (h : Singular (family m n t).coeff) (P Q R S : List ℕ)
    (hs : S = [] ∨ cubic 1 t = 0) (hc : vanish 31 (combo (coeff m n) (row P) (row Q) (row R)
      (mul (row S) (row [2,21,30,10]))) = true) : False := by
  let σ : ℕ → E := fun _ => t
  have he : Check.value σ 2 = t := Check.value_prime σ (by decide : Nat.Prime 2)
  have hk (i : ℕ) := coeff_ok σ m n i
  rw [he] at hk
  have h₇ := (row_ok σ S).times (row_ok σ [2,21,30,10])
  have ht : val (Check.value σ 2) S * val (Check.value σ 2) [2,21,30,10] = 0 := by
    rcases hs with rfl|hs
    · simp [val]
    apply mul_eq_zero.mpr (Or.inr ?_)
    rw [he]
    norm_num [val,Finset.sum_range_succ]
    unfold cubic at hs
    linear_combination hs
  rw [ht] at h₇
  exact contradiction hk h (row_ok σ P) (row_ok σ Q) (row_ok σ R) h₇ hc

theorem candidate_false {p q : Polynomial E} (h : Singular p.coeff)
    (hk : p.coeff 0 = 1) (hf : GD.Agree 31 (p^3) q) (hc : Candidate q) : False := by
  cases hc with
  | ten a b ha =>
    exact test_false (h.family hk ha hf) [14,17,17,1,18] [22,23,11,6] [14,24] []
      (Or.inl rfl) (by decide +kernel)
  | two a b ha =>
    exact test_false (h.family hk ha hf) [22,10,1,8,19] [22,22,13,8] [27,27] []
      (Or.inl rfl) (by decide +kernel)
  | mixed a b ha _ _ he =>
    refine test_false (h.family hk ha hf) [1,11,14] [] []
      [2,28,1,18,7,17,9,20,16,2,15,5,12,10,17,11,6,11,3,9,6,10,23,25,26,2]
      (Or.inr ?_) (by decide +kernel)
    unfold cubic at he ⊢
    field_simp
    linear_combination he

end J2.ThreeFortyFour.Nine
