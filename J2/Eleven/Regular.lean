module

public import J2.Eleven.Read
public import J2.Eleven.Pull

/-! # Exclusion of every regular outer center for the elevenfold case -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R W : Plane K} {J β : K} {n γ i j : ℕ}
open Moment Residue Light
variable [CharZero K] [IsAlgClosed K]

theorem Column.light (h : Column P Q f J) :
    ∃ T : Plane K, Deep 3 9 (subst (x K) T P) ∧ (border T).eval 0 ≠ 0 ∧
      (derivative (border T)).eval 0 ≠ 0 := by
  classical
  obtain ⟨β,hβ,hf⟩ := h.shape
  have ho : f.rootMultiplicity β = 1 := by
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by simp [IsRoot,hβ]),rootMultiplicity_X_sub_C,ite_eq_left rfl]
  have hs : Starts (center β P) 3 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    (by rw [h.first,order_pow h.monic.ne_zero,ho])
  have hj : localJac 9 12 (center β P) (center β Q) = MvPolynomial.C J*x K^19 := by
    rw [center,localJac_subst_y]
    rw [show localJac 9 12 P Q = MvPolynomial.C J*x K^19 from h.equation]
    simp [y]
  obtain ⟨U,path,_,hb⟩ := GD.light_lower (E := 9) (F := 12) (c := 2) hs
    (by decide) (by decide) hj h.jn (by decide +kernel)
  have hd : Deep 3 9 U :=
    (weaken (u := 3) (v := 1) hb (by decide) (by decide))
  obtain ⟨p,hp,rfl⟩ := arc path
  exact ⟨_,hd,by simp [border_along,hp,hβ],by simp [border_along]⟩

theorem Data.light (h : Data γ P Q R f J) :
    ∃ T : Plane K, Deep 3 9 (subst (x K) T P) ∧ (border T).eval 0 ≠ 0 ∧
      (derivative (border T)).eval 0 ≠ 0 := h.column.light

theorem Column.exclude_shift (h : Column P Q f J) (hp : Frame 3 P) (hq : Frame 4 Q)
    {u : Polynomial K} (hu : u.eval 0 = 0)
    (hb : Bound (axis 0) (translateY u (angular 3 P)) (↑(3:ℕ))) : False := by
  obtain ⟨T,ht,h₀,h₁⟩ := h.light
  obtain ⟨v,hh⟩ := hp.probe (by decide) (by decide) ht h₀ h₁ u
  exact translated_exclude h hp hq hu (v.reflected_cubic (a := 3) (by decide) hb
    (hp.vertical.translateY u) hh)

theorem Data.exclude_regular (h : Data γ P Q R f J) (hv : Regular P Q) : False := by
  obtain ⟨hp,hq⟩ := h.frames hv
  obtain ⟨u,hu,hb⟩ := hv.shift hp
  exact h.column.exclude_shift hp hq hu hb

end J2.Eleven
