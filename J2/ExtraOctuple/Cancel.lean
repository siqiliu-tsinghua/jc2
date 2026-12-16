module

public import J2.ExtraOctuple.Sharp

/-! # Cancellation of the first two octuple moments -/

@[expose] public section
noncomputable section
namespace J2.ExtraOctuple
open Polynomial Residue Poles Minors Octuple RationalMinors

variable {K : Type*} [Field K] {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K] {a b c : K}

theorem Input.leading (t : Input P Q f J) (s : Trio f z w u)
    (ha : Signal (left P) (right Q) z a) (hb : Signal (left P) (right Q) w b)
    (hc : Signal (left P) (right Q) u c) (g : Minors.Table (left P) (right Q) B 54 30 1 M)
    (he : border B = border (left P)) (hi : i ≤ 2) :
    At 3 (M i) (z^i*a+w^i*b+u^i*c) := by
  obtain ⟨R,hR,hM⟩ := g i hi
  have hv {k} (hk : k ≤ 3) : (M i).coeff k =
      if k = 3 then z^i*a+w^i*b+u^i*c else 0 := by
    rw [← hM,slice_coeff]
    exact marked t.face s ha hb hc hR hk he
  have hd : X^3 ∣ M i := X_pow_dvd_iff.mpr fun k hk => by rw [hv hk.le,ite_eq_right hk.ne]
  obtain ⟨L,hL⟩ := hd
  refine ⟨L,hL,?_⟩
  have hx := hv le_rfl
  rw [ite_eq_left rfl,hL,← zero_add 3,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hx
  exact hx

theorem Input.singular (t : Input P Q f J) (s : Trio f z w u)
    (ha : Signal (left P) (right Q) z a) (hb : Signal (left P) (right Q) w b)
    (hc : Signal (left P) (right Q) u c) (hh : 1 ≤ h) (hh' : h ≤ 2) :
    (Matrix.of fun r s : Fin h =>
      z^(r.val+s.val)*a+w^(r.val+s.val)*b+u^(r.val+s.val)*c).det = 0 := by
  by_contra hn
  apply t.vanish s hh hh'
  intro B L g e
  have ht := At.det (r := fun _ : Fin h => 3) (s := fun _ => 0)
    (A := principal L h)
    (G := Matrix.of fun r s : Fin h => z^(r.val+s.val)*a+w^(r.val+s.val)*b+u^(r.val+s.val)*c)
    fun r s' => t.leading s ha hb hc g e (i := r.val+s'.val) (by omega)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Finset.sum_const_zero,
    add_zero,mul_comm] at ht
  refine ⟨?_,ht.coeff.trans_ne hn⟩
  obtain ⟨L',hL',_⟩ := ht
  exact ⟨L',hL'⟩

/-- Both low moments of the three distinct heavy positions vanish. -/
theorem Input.cancel (t : Input P Q f J) (s : Trio f z w u)
    (ha : Signal (left P) (right Q) z a) (hb : Signal (left P) (right Q) w b)
    (hc : Signal (left P) (right Q) u c) :
    a+b+c = 0 ∧ z*a+w*b+u*c = 0 := by
  have h₁ := t.singular s ha hb hc (h := 1) (by decide) (by decide)
  have h₂ := t.singular s ha hb hc (h := 2) (by decide) le_rfl
  rw [Matrix.det_fin_one] at h₁
  rw [Matrix.det_fin_two] at h₂
  norm_num at h₁ h₂
  rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h₂
  exact ⟨h₁,(mul_eq_zero.mp h₂).elim id id⟩

end J2.ExtraOctuple
