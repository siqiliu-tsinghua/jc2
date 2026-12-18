module

public import J2.Twelve375.Split
public import J2.Light.Pair
public import J2.Cover.Full

/-! # The reflected zero of order nine supplies the second arc -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable [CharZero K] [IsAlgClosed K]

structure Input (P Q : Plane K) (f : Polynomial K) (J z : K) : Prop where
  slopeP : Window P 3 z
  slopeQ : Window Q 5 z
  nz : z ≠ 0
  arcP : Light.Deep 5 45 (translateY f (turn 45 P))
  arcQ : Light.Deep 5 75 (translateY f (turn 75 Q))
  jn : J ≠ 0
  equation : localJac 45 75 (turn 45 P) (turn 75 Q) = MvPolynomial.C J*(x K^116*y K^2)

omit [CharZero K] [IsAlgClosed K] in
theorem reversed (h : Data 3 5 15 4 15 1 P Q R f J) (hz : z ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 3) (a : K)
    (ht : Bound ordinary (tilt a (center z P)) 45) :
    Starts (center (-z)⁻¹ (turn 45 (tilt a (center z P)))) 9 := by
  have hd : (border (tilt a (center z P))).natDegree = 45 := by
    rw [border_tilt,border_center,natDegree_comp,natDegree_X_add_C,mul_one,
      h.first,natDegree_pow,h.degree]
  have ho : (border (turn 45 (tilt a (center z P)))).rootMultiplicity (-z)⁻¹ = 9 := by
    have ht' : Bound ordinary (tilt a (center z P)) (↑(45:ℕ)) := ht
    change (border (turn (↑(45:ℕ)) (tilt a (center z P)))).rootMultiplicity (-z)⁻¹ = 9
    rw [ht'.turn_border_eq,← hd,← reverse,order_reverse _ (neg_ne_zero.mpr hz),border_tilt,
      border_center,h.first,order_comp (pow_ne_zero 3 h.monic.ne_zero)
        (by simp),eval_add,eval_X,eval_C,neg_add_cancel,order_pow h.monic.ne_zero,h₀]
  have hn : border (turn 45 (tilt a (center z P))) ≠ 0 := fun he => by simp [he] at ho
  exact row_center_starts hn ho

theorem gather (h : Data 3 5 15 4 15 1 P Q R f J)
    (h₀ : f.rootMultiplicity 0 = 3) (hz : z ≠ 0) (hk : f.rootMultiplicity z = 12) :
    ∃ U V p w, Input U V p (-J) w := by
  obtain ⟨a,w,hw,ha,hb⟩ := windows (h.chart hk (by decide))
    (Cluster.parent_of_order (by decide) h.monic.ne_zero h.first (w := 0) (by rw [h₀]) z)
    h.table.first h.table.second
  have he := reversed h hz h₀ a ha.total
  have hj : localJac 45 75 (tilt a (center z P)) (tilt a (center z Q)) =
      MvPolynomial.C J*x K^116 := by
    change localJac (↑(3*15:ℕ)) (↑(5*15:ℕ)) _ _ = _
    rw [tilt,localJac_subst_y,h.toFace.centered]
    simp [shiftY,y]
  have hs := turn_source_pow ha.total hb.total hj (m := 2) (by decide)
  obtain ⟨p,_,h₁,h₂⟩ := Light.unit_arc (a := 5) (E := 45) (F := 75) (c := 4)
    he (by decide) (by decide) (by decide) (W := MvPolynomial.C (-J)*y K^2)
    (hs.trans (by ring)) (by simp [hz,h.jn]) (by decide +kernel)
  exact ⟨_,_,p,w,ha,hb,hw,h₁,h₂,neg_ne_zero.mpr h.jn,hs⟩

theorem input (g : Branch P Q H z 75 3 5 60 15 5 1 15 4 12) :
    ∃ U V p, ∃ J w : K, Input U V p J w := by
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hm := g.corners ho hz
  rw [show (Sieve.Edge.mk 60 15 5 1 15 4 12).corners 3 5 = [(0,[12])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 12 := by rw [← Opposite.masses_total,hm.2]; rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 3 := by
    rw [GD.unit_order g.col_ne,g.column_mass ho,hd]
  have hk : (GD.unitLeading (col H)).rootMultiplicity (z^5) = 12 := by
    rw [(g.column_positions ho).order (pow_ne_zero 5 g.root_ne),pow_one,hz]
  obtain ⟨_,_,_,I,h⟩ := Cover.full_coordinates g (γ := 6) rfl rfl
  obtain ⟨_,_,_,t⟩ := h.unit (by decide) (by decide) (by omega) (by omega) (fun i _ hi => by omega)
  obtain ⟨U,V,p,w,t⟩ := gather t h₀ (pow_ne_zero 5 g.root_ne) hk
  exact ⟨U,V,p,-I,w,t⟩

end J2.Twelve375
