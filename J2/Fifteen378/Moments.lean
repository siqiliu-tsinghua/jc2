module

public import J2.Fifteen378.Exterior
public import J2.Residue.ScaleZero
public import J2.Residue.ReadZoom
public import J2.Residue.Select

/-! # Two vanishing moments on the lowered chart -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {f : K[X]}
    {J : K}

theorem level_shifted (hp : Level (dir 1 2) P 42) (a b : K) :
    Level (dir 1 2) (shifted a b P) 42 := by
  have hx := bound_x K (dir 1 2)
  have hy (i : ℕ) (hi : i ≤ 2) (t : K) := bound_shiftY (w := dir 1 2) (n := i) (by simp; omega) t
  exact (hp.subst hx (hy 1 (by decide) a)).subst hx (hy 2 le_rfl b)

theorem weighted_zoom (t : Tie P Q 2 3 15 2 1) (hv : Value P (y K*Q) 30 320 48 0) :
    AtIndex (focus 2 1 30 P) (y K*focus 2 1 45 Q) 30 160 14 0 := by
  have hh : zoom 2 1 Q = x K^(2*45)*focus 2 1 45 Q := by
    have hq : Bound (inward 2 1) Q (-((↑(2:ℕ):ℤ)*↑(45:ℕ))) := t.second
    rw [focus,← Nat.cast_mul]
    rw [← Nat.cast_mul] at hq
    exact zoom_eq hq
  refine hv.zoom_to (by decide) t.ap t.bp t.first (n := 2+2*45) ?_ rfl (by decide)
  rw [map_mul,hh,show zoom 2 1 (y K) = x K^2*y K from subst_y _ _,pow_add]
  exact mul_mul_mul_comm _ _ _ _

variable [CharZero K] [IsAlgClosed K]

theorem Base.moments (h : Base P Q f J) (hp : Level (dir 1 2) P 42) :
    Value P Q 30 320 46 0 ∧ Value P (y K*Q) 30 320 48 0 := by
  have hg : Guides P (↑(42*2:ℕ)) Q (↑(63*2:ℕ)) (↑(63*2:ℕ)) := h.outer.1
  have hq := hg.bound_at (by decide) (by decide) h.vertex
    (fun hz => pow_ne_zero 3 h.monic.ne_zero (by rw [← h.second,hz,map_zero])) hp
  have h₁ : Bound (dir 1 (↑(2:ℕ))) P (↑(42:ℕ)*↑(2:ℕ)) := hp
  have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
  obtain ⟨R,ht⟩ := table (n := 63) ⟨h₁.axis_of_level (by decide),
    by rw [h₁.slice_corner,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]⟩
    (by decide) (by decide) h₁ hq
  have h₂ : Bound (dir 1 (↑(2:ℕ))) (y K*Q) (↑(64:ℕ)*↑(2:ℕ)) := (bound_y K _).mul ht.second
  obtain ⟨S,hs⟩ := table ht.monic (by decide) (by decide) h₁ h₂
  have he : entry R 46 (42-1) = 0 := by
    by_contra hn
    have := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    norm_num [wt_idx] at this
  have he' : entry S 48 (42-1) = 0 := by
    by_contra hn
    have := hs.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    norm_num [wt_idx] at this
  have hz (t : K) : (border P).rootMultiplicity t = 2*f.rootMultiplicity t := by
    rw [h.first,order_pow h.monic.ne_zero]
  constructor
  · rw [← he]
    refine (ht.forward 320).select_zero (by rw [hz,h.mark]) (by decide) (by decide)
      (by decide) h.source ?_
    intro t hn _
    have := Cover.two_orders h.monic.ne_zero hn
    rw [h.mark,h.degree] at this
    rw [hz]
    constructor <;> omega
  have hw := (hs.forward 320).select_power (z := 0) (k := 30) (by rw [hz,h.mark])
    (by decide) (by decide) (i := 48) (by decide) (h.source.multiple _) (by
      intro t hn _
      have := Cover.two_orders h.monic.ne_zero hn
      rw [h.mark,h.degree] at this
      rw [hz]
      constructor <;> omega)
  simpa only [he',center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw

end J2.Fifteen378
