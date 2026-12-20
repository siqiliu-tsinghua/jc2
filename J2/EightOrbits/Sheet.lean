module

public import J2.EightOrbits.Lower
public import J2.CommonRow.Descendants
public import J2.CommonRow.Lower
public import J2.Residue.Regular
public import J2.Residue.LevelZero
public import J2.Residue.Select
public import J2.Residue.Passage
import J2.OneFifty.Endgame

/-! # A polynomial chart at infinity with a reserved centre of order nine -/

@[expose] public section
noncomputable section
namespace J2.EightOrbits
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Sheet (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 2 3 33 3 33 P Q f J where
  nonzero : z ≠ 0
  large : f.rootMultiplicity z = 24
  small : f.rootMultiplicity 0 = 9
  support : Bound (inward 4 1) Q (-99)
  upper : Level (dir 1 5) P 66
  index : Index 2 3 33 162 P Q f 110

theorem sheet (h : Branch P Q H z 132 2 3 99 33 4 1 33 3 24) :
    ∃ U V f J w, Sheet (K := K) U V f J w := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hw : 0 < L.rootMultiplicity (z^4) := hz.symm ▸ h.edge.kp
  obtain ⟨w,hw₀,hw'⟩ := Cluster.realize h.col_ne ht
    ((masses_mem L).mpr ⟨_,(GD.root_mem ht.ne).mpr hw,hz⟩)
  obtain ⟨α,β,J,ha,hb,g⟩ := Cover.face_coordinates h
  have he : (GD.unitLeading (col H)).rootMultiplicity w = 24 := (GD.unit_order h.col_ne w).trans hw'
  have hu := Cover.original_bound h.leading_left.bound α
  have hs : (GD.unitLeading (col H)).rootMultiplicity 0 = 9 := by
    have hl := Cover.two_orders g.monic.ne_zero hw₀
    rw [g.degree,he] at hl
    have hr : Starts (MvPolynomial.C α*reindex (mixed (↑(4:ℕ)) (↑(1:ℕ))) (↑(2*33:ℕ)) 1 P)
        (2*(GD.unitLeading (col H)).rootMultiplicity 0) := by
      constructor
      · rw [g.first]
        exact pow_ne_zero _ g.monic.ne_zero
      rw [g.first,← row_order_zero,order_pow g.monic.ne_zero]
    have hm := hu _ hr.mem
    simp [wt_inward] at hm
    omega
  obtain ⟨i,hi⟩ := CommonRow.index g (z := w) (by rw [he]; decide) (by rw [he]; decide)
  have hm := hi.mem g (l := [9,24]) (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ⟨0,hs⟩
    exact ⟨w,he⟩) 2
  rw [show candidates 2 2 3 33 3 [9,24] = [110] by decide +kernel,
    List.mem_singleton] at hm
  subst i
  exact ⟨_,_,_,_,_,g,hw₀,he,hs,Cover.original_bound h.leading_right.bound β,
    (Cover.level (B := 33) (γ := 5) rfl rfl h.degrees.left h.leading_left.bound).C_mul α,hi⟩

theorem Sheet.lower (h : Sheet P Q f J z) :
    ∃ A : K[X], X^2 ∣ A ∧ Level (dir 1 1) (translateY A P) 66 ∧
      Level (dir 1 1) (translateY A Q) 99 := by
  have e : Exterior 2 3 33 3 33 110 1 P Q f J := by
    refine ⟨h.toFace,h.index,rfl,by decide,⟨0,by rw [h.small]; decide,by rw [h.small]; decide⟩,?_⟩
    intro j h₁ h₂ h₃
    norm_num at h₁ h₂ h₃ ⊢
    omega
  let R := fun (U V : Plane K) => ∃ A : K[X], X^2 ∣ A ∧ U = translateY A P ∧ V = translateY A Q
  have he (F : Plane K) : F = translateY 0 F := by simp [translateY]
  have hi : R P Q := ⟨0,dvd_zero _,he _,he _⟩
  obtain ⟨U,V,_,⟨A,hA,rfl,rfl⟩,hp,hq⟩ := e.lower R (by
    intro F G j c hj ht
    obtain ⟨A,hA,rfl,rfl⟩ := ht
    refine ⟨C c*X^j+A,dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _) hA,?_,?_⟩ <;>
      simp [translateY,subst_subst,shiftY,subst_along,add_assoc]) hi (by decide : 1 ≤ 5) h.upper
  exact ⟨_,hA,hp,hq⟩

end J2.EightOrbits
