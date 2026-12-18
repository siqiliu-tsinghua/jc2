module

public import J2.Twenty345.Variation.Test
public import J2.GD.Flux.Apply

/-! # First variation at a translated triple root -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}
variable {f : K[X]} {T : Plane K}
open Poles Minors

structure Local (P Q : Plane K) (z w u c : K) : Prop where
  small : X^6 ∣ X*coeffX (center z P) 1
  tangent : X^6 ∣ coeffX (center z P) 1+derivative (border (center z P))*C u
  scale : 3*(coeffX (center z P) 1+derivative (border (center z P))*C u).coeff 6 =
    -16*c*(border (center z P)).coeff 6
  base : ∀ v, Value (center z P) (center z Q) 6 128 6 v → v = w
  next : ∀ j v, Value (center z P) (center z (y K^j*Q)) 6 128 7 v →
    3*v = (4*c*z^j+3*u*(derivative (X^j)).eval z)*w

omit [CharZero K] in
theorem layer (hp : Bound (inward 3 2) U (-((3:ℤ)*6))) : X^6 ∣ coeffX U 1 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeffX_coeff]
  by_contra hn
  have := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at this
  omega

theorem local_read (h : Tie U V 2 3 3 3 2)
    (he : localJac 10 15 U V = MvPolynomial.C J*x K^21) (hn : J ≠ 0)
    (ha : EndForm 2 3 3 2 (border (angle 6 U)) (border (angle 9 V)) a (2*J))
    (hu : a ≠ 0)
    (hw : Carry (center z P) (center z Q) U V u T)
    (hb : border U = border (center z P))
    (hm : coeffX U 1 = coeffX (center z P) 1+derivative (border (center z P))*C u)
    (hd : X^5 ∣ derivative (border (center z P))) :
    ∃ w c, Local P Q z w u c := by
  obtain ⟨b,hc⟩ := clean h he ha.da hn
  let M := subst (x K) (shiftY 2 b)
  have ht := h.late_shift (by decide : 3 < 2*2) b
  obtain ⟨S,hs⟩ := later hw b
  have h₀ : border (angle 6 (M U)) = border (angle 6 U) := by
    unfold M
    rw [above h.first,border_subst]
    simp [shiftY]
  have h₁ : border (angle 9 (M V)) = border (angle 9 V) := by
    unfold M
    rw [above h.second,border_subst]
    simp [shiftY]
  have hj : localJac 10 15 (M U) (M V) = MvPolynomial.C J*x K^21 := by
    unfold M
    rw [localJac_subst_y,he]
    simp [shiftY,x,y]
  have hj' : localJac 2 3 (angle 6 (M U)) (angle 9 (M V)) = MvPolynomial.C (2*J) := by
    simpa [angle] using inward_source ht.first ht.second hj
  obtain ⟨t,hb'⟩ := endScale ha hu (by simp [hn])
  obtain ⟨c,hc',hc''⟩ := terminal (h₀ ▸ ha.da) (h₁ ▸ ha.db) hj' (by simp [hn]) hc
    (second ht.first).1
  have hm' : coeffX (M U) 1 = coeffX U 1 := by rw [first_shift _ _ (by decide)];simp
  refine ⟨3*t^2*a/4,c,?_,hm ▸ layer h.first,?_,?_,?_⟩
  · rw [show (6:ℕ) = 1+5 by decide,pow_add,pow_one]
    apply mul_dvd_mul_left
    rw [eq_sub_of_add_eq hm.symm]
    exact dvd_sub ((pow_dvd_pow X (by decide : 5 ≤ 6)).trans (layer h.first))
      (dvd_mul_of_dvd_left hd _)
  · rw [← hm,← hb]
    rw [(second ht.first).2,hm',h₀] at hc'
    exact hc'.trans (by rw [show (border (angle 6 U)).coeff 6 = (border U).coeff 6 from
      h.first.initial_top (by decide)])
  · intro v hv
    have hv' : Value (center z P) (center z (1*Q)) 6 128 6 v := by simpa using hv
    obtain ⟨D,hD,hd',hh⟩ := hw.leading hv' (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
      (n := 9) h.first h.second (d := 0) (by rw [pow_zero,one_mul]) (by decide) (by decide) ha.da
    rw [test_border (by decide) (by decide)] at hh
    have ht' : (initialCol U 3 2 6).coeff 6 = a^2 := ha.leadA
    rw [ht'] at hd'
    simpa using hb'.base ha.da hD hd' hh
  · intro j v hv
    have hx := hs.descend hv (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
      (n := 9) ht.first ht.second (d := 0) (L := 3) (j := 2)
      (by rw [pow_zero,one_mul]) (by decide) (by decide)
    have h₃ := base ha.da ha.leadA hb'
    rw [← h₀,← h₁] at h₃
    obtain ⟨ha',hb''⟩ := power z u (zoom 3 2 S) j
    have ht' := hc'' (by rw [test_border (by decide) (by decide),map_pow,border_y,
      eval_pow,eval_X]) ha' hb'' h₃ hx
    linear_combination ht'

end J2.Twenty345.Variation
