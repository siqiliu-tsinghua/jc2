module

public import J2.TwoForty.Triple.Balance
public import J2.Residue.ReadZoom

/-! # The two successive zooms at a triple point -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q : Plane K} {J z α β a : K}
    {f : Polynomial K} {n B : ℕ}

def stage (z α β : K) (n : ℕ) (P : Plane K) :=
  Residue.slide α β (center z (inner n P))

def corner (z α β : K) (n m : ℕ) (P : Plane K) :=
  Cluster.focus 5 2 m (stage z α β n P)

/-- The composition of the two local coordinate changes, with no powers
of the first variable removed. -/
def view (z α β : K) :=
  (zoom 5 2 (K := K)).comp ((Residue.slide α β).comp ((center z).comp (zoom 1 1)))

@[simp] theorem view_x (z α β : K) : view z α β (x K) = x K^2 := by
  simp [view,Residue.slide,center,zoom]

@[simp] theorem view_y (z α β : K) :
    view z α β (y K) = x K^2*(C z+C α*x K^2+C β*x K^4+x K^5*y K) := by
  simp [view,Residue.slide,center,zoom]
  ring

structure Point (P Q : Plane K) (J : K) (f : Polynomial K) (z α β : K) : Prop
    extends Site P Q J f z where
  tie : Tie (stage z α β 12 P) (stage z α β 16 Q) 3 4 3 5 2
  form : ∃ u, EndForm 3 4 3 2 (border (corner z α β 12 9 P)) (border (corner z α β 16 12 Q))
    u (2*J)

theorem Site.point [CharZero K] [IsAlgClosed K] (h : Site P Q J f z)
    (hp : Grid (center z (inner 12 P)) 0 B 0) :
    ∃ α β, (B = 2 → α = 0) ∧ Point P Q J f z α β := by
  obtain ⟨U,V,path,t,g⟩ := h.terminal
  obtain ⟨α,β,he,rfl,rfl⟩ := Shifts.short path h.chart hp t (by decide)
  exact ⟨α,β,he,h,t,g⟩

theorem TripleAt.point [CharZero K] [IsAlgClosed K] (h : TripleAt P Q J) :
    ∃ f z α β, Point P Q J f z α β := by
  obtain ⟨f,z,hs⟩ := h
  obtain ⟨α,β,_,ht⟩ := hs.point (grid_one _)
  exact ⟨f,z,α,β,ht⟩

theorem Frame.point [CharZero K] [IsAlgClosed K] (h : Frame P Q a J f) :
    ∃ g z β, Point P Q J g z 0 β := by
  obtain ⟨g,z,hs⟩ := h.origin
  have hg : Grid (inner 12 P) 0 2 0 := by
    intro m hm
    obtain ⟨w,hw,rfl⟩ := reindex_hit hm
    have ht := h.left.parity _ hw
    unfold Nat.ModEq at ht
    rw [idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (h.left.low _ hw)),wt_inward]
    omega
  have hc : Grid (center z (inner 12 P)) 0 2 0 := by
    simpa [shiftY,center] using hg.shift (a := 0) (by decide) z
  obtain ⟨α,β,he,ht⟩ := hs.point hc
  rw [he rfl] at ht
  exact ⟨g,z,β,ht⟩

namespace Point

variable (h : Point P Q J f z α β)
include h

theorem terminal_jac :
    localJac 3 4 (corner z α β 12 9 P) (corner z α β 16 12 Q) = C (2*J) := by
  have hj : localJac 24 32 (stage z α β 12 P) (stage z α β 16 Q) = C J*x K^50 := by
    unfold stage Residue.slide
    rw [localJac_subst_y,h.centered]
    simp [x,y]
  have hx := inward_source h.tie.first h.tie.second hj
  simpa [corner,Cluster.focus] using hx

theorem expand_left : view z α β P = x K^69*corner z α β 12 9 P := by
  have ht : Bound (inward 5 2) (stage z α β 12 P) (-↑(45:ℕ)) := h.tie.first
  rw [view,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,zoom_eq (m := 12) h.hp,
    map_mul,map_pow,show center z (x K) = x K by simp [center],map_mul,map_pow,
    show Residue.slide α β (x K) = x K by simp [Residue.slide],map_mul,map_pow,
    show zoom 5 2 (x K) = x K^2 by simp [zoom]]
  change (x K^2)^12 * zoom 5 2 (stage z α β 12 P) = _
  rw [zoom_eq ht,← mul_assoc,← pow_mul,← pow_add]
  rfl

theorem expand_right : view z α β Q = x K^92*corner z α β 16 12 Q := by
  have ht : Bound (inward 5 2) (stage z α β 16 Q) (-↑(60:ℕ)) := h.tie.second
  rw [view,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,zoom_eq (m := 16) h.hq,
    map_mul,map_pow,show center z (x K) = x K by simp [center],map_mul,map_pow,
    show Residue.slide α β (x K) = x K by simp [Residue.slide],map_mul,map_pow,
    show zoom 5 2 (x K) = x K^2 by simp [zoom]]
  change (x K^2)^16 * zoom 5 2 (stage z α β 16 Q) = _
  rw [zoom_eq ht,← mul_assoc,← pow_mul,← pow_add]
  rfl

end Point

end J2.TwoForty.First
