module

public import J2.Twin107.Weights
public import J2.Twin107.Read
public import J2.Residue.FirstWidth
public import J2.MomentOrder.Group

/-! # Only the two prescribed blocks survive at the selected order -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}

open Minors Hankel

variable [CharZero K] [IsAlgClosed K]
    {p : Fin 2 → K} (h : Model P Q R f J p) {x₁ x₂ : Slot}
    (hr : Read P (vertical (weight p x₁)*vertical (weight p x₂)*Q) P 70 100 g)

namespace Model
include h hr

/-- Up to the selected entry, all the other local residues are zero.
The same assertion also applies to the off-diagonal blocks. -/
theorem selected (hi : 2*i ≤ step x₁+step x₂) :
    Value (center (p x₁.2) P) (center (p x₁.2) (vertical (weight p x₁*weight p x₂)*Q))
      18 100 i (g.coeff i) := by
  have hu : i ≤ 7 := by unfold step at hi; omega
  rw [← map_mul vertical] at hr
  obtain ⟨T,ht,rfl⟩ := hr
  rw [slice_coeff]
  refine ht.select_local (k := 18) (by rw [h.first,order_pow h.monic.ne_zero,h.order])
    (by decide) (by decide) (by omega) ?_
  intro z k v hz hk he hv
  rw [h.first,order_pow h.monic.ne_zero] at he
  by_cases he' : ∃ j, z = p j
  · obtain ⟨j,rfl⟩ := he'
    have hj : j ≠ x₁.2 := fun he => hz (by rw [he])
    rw [h.order j] at he
    subst k
    obtain ⟨hl,_,hs⟩ := limits x₁ x₂ j
    exact early (h.tie j) (product p x₁ x₂ j) hl hv (hi.trans_lt (hs (.inl hj)))
  have hl := h.light z (not_exists.mp he')
  rw [map_mul] at hv
  exact MomentOrder.light (h.source.centered z).single (l := 2) (by omega)
    (by decide) (by omega) hk (by omega) hv

theorem quiet (hi : 2*i ≤ step x₁+step x₂)
    (hs : 2*i < step x₁+step x₂ ∨ x₁.2 ≠ x₂.2) : g.coeff i = 0 := by
  obtain ⟨hl,he,ht⟩ := limits x₁ x₂ x₁.2
  refine early (h.tie x₁.2) (product p x₁ x₂ x₁.2) hl (h.selected hr hi) ?_
  rcases hs with hh|hh
  · exact hh.trans_le he
  exact hi.trans_lt (ht (.inr hh))

theorem initial : At (step x₁+step x₂) (expand K 2 g)
      ((expand K 2 g).coeff (step x₁+step x₂)) := by
  have hd : X^(step x₁+step x₂) ∣ expand K 2 g := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_expand (by decide)]
    split
    · exact h.quiet hr (by omega) (.inl (by omega))
    exact rfl
  obtain ⟨W,hw⟩ := hd
  refine ⟨W,hw,?_⟩
  rw [hw,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]

end Model

def localBlock (r : ℕ → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => if 2 ∣ 10+i.val+j.val then r ((10+i.val+j.val)/2) else 0

omit [CharZero K] [IsAlgClosed K] in
theorem det_localBlock (r : ℕ → K) : (localBlock r).det = delta r := by
  rw [Matrix.det_fin_three]
  norm_num [delta,localBlock]
  ring

theorem Model.blocks (h : Model P Q R f J p) :
    ∃ D : Fin 2 → Matrix (Fin 3) (Fin 3) K, (Matrix.blockDiagonal D).det ≠ 0 ∧
      ∀ (r s : Slot) {g : K[X]},
        Read P (vertical (weight p r)*vertical (weight p s)*Q) P 70 100 g →
        (expand K 2 g).coeff (step r+step s) = Matrix.blockDiagonal D r s := by
  choose c hc ht using fun j => h.values j (unit h.inj j)
  refine ⟨fun j => localBlock (c j),?_,?_⟩
  · rw [Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (det_localBlock _).trans_ne (hc j)
  rintro ⟨r,j⟩ ⟨s,k⟩ g hg
  by_cases e : j = k
  · subst k
    have hstep : step (r,j)+step (s,j) = 10+r.val+s.val := by simp only [step]; omega
    rw [Matrix.blockDiagonal_apply_eq,hstep,coeff_expand (by decide),localBlock,Matrix.of_apply]
    split
    · have hs : 2*((10+r.val+s.val)/2) = 10+r.val+s.val := by omega
      have hv := h.selected hg (i := (10+r.val+s.val)/2) (by rw [hstep,hs])
      refine ht j (l := r.val+s.val) ?_ (by omega) (by omega) hv
      rw [factor,factor,pow_add,mul_mul_mul_comm,← sq]
    rfl
  rw [Matrix.blockDiagonal_apply_ne _ _ _ e,coeff_expand (by decide)]
  split
  · exact h.quiet hg (by omega) (.inr e)
  rfl

end J2.Twin107
