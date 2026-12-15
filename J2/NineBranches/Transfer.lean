module

public import J2.NineBranches.Split
public import J2.Poles.Angle
public import J2.Residue.ReadZoom

/-! # Transport from the ninefold root to the two weighted residue obstructions -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}
variable {a b e : ℕ}

theorem Opening.low (h : Opening P Q H a b e) (hi : i ≤ 16)
    (hv : Value P Q 27 320 i v) : v = 0 := by
  rcases h.cases with ⟨rfl,rfl,rfl,hz⟩|⟨rfl,rfl,rfl,_⟩
  · have t := h.tie
    by_cases hh : 2*i < 30
    · exact hv.early (by decide) t.ap t.bp t.first t.second (by omega) (by decide)
    let j := 2*i-30
    have hj : j ≤ 2 := by dsimp [j]; omega
    have hw := hv.next (by decide) t.ap t.bp t.first t.second (j := j) (M := 128)
      (by dsimp [j]; omega) (by decide)
    apply h.base.after_split t h.cut h.split (G := 1) (N := 128) (i := j)
      (by rw [one_mul]; exact hw) (by omega)
    intro z m hm he
    by_cases ht : z = 0
    · rw [ht,hz] at he
      subst m
      exact .inr ⟨by decide,1,3,by decide +kernel,by decide,rfl,by omega,by decide⟩
    have hh : m = 1 := by have := h.other z ht; omega
    rw [hh]
    exact .inr ⟨by decide,8,3,by decide +kernel,by decide,rfl,by omega,by decide⟩
  exact hv.early (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second (by omega) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (t : Tie P Q 3 4 9 a b) (hv : Value P (y K*Q) 27 320 18 0)
    (hi : i+(a+a*36) = b*18+a*26) (hn : a*27+(a+a*36+128) ≤ b*320) :
    AtIndex (focus a b 27 P) (y K*focus a b 36 Q) 27 128 i 0 := by
  have hh : zoom a b Q = x K^(a*36)*focus a b 36 Q := by
    have hq : Bound (inward a b) Q (-((a:ℤ)*↑(36:ℕ))) := t.second
    rw [focus,← Nat.cast_mul]
    rw [← Nat.cast_mul] at hq
    exact zoom_eq hq
  refine hv.zoom_to (by decide) t.ap t.bp t.first (n := a+a*36) ?_ hi hn
  rw [map_mul,hh,show zoom a b (y K) = x K^a*y K from subst_y _ _,pow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem Opening.high (h : Opening P Q H a b e) (hv : Value P (y K*Q) 27 320 18 0) :
    False := by
  obtain ⟨α,β,J,hα,_,g⟩ := normalized_child h.base h.tie h.cut h.split
  have ho := GD.unit_order (h.split.col_ne h.tie.bp)
  rcases h.cases with ⟨rfl,rfl,rfl,hz⟩|⟨rfl,rfl,rfl,hz⟩
  · have ht := (weighted h.tie hv (i := 3) rfl (by decide)).scale_zero hα β
    rw [mul_left_comm (MvPolynomial.C β)] at ht
    exact seven g ((ho 0).trans hz) (fun t hh => (ho t).le.trans (h.other t hh)) ht
  have ht := (weighted h.tie hv (i := 1) rfl (by decide)).scale_zero hα β
  rw [mul_left_comm (MvPolynomial.C β)] at ht
  obtain ⟨d,hd,hf⟩ := shape h.split hz
  refine eight g ((ho 0).trans hz) hf hd ?_ ht
  have hg := (grid_one P).zero_child h.tie.first
  simp only [centerFace,map_zero,add_zero,subst_id] at hg
  exact (grid_C α 13 8).mul hg

end J2.NineBranches
