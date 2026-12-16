module

public import J2.TwinFour.Correction

/-! # Transport of the same corrected polynomial through the two ramified faces -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}
variable {Φ : ℕ → Plane K → Plane K → Plane K}

theorem parent_origin (ha : a ≠ 0) : (parent a).rootMultiplicity 0 = 1 := by
  have hn := monic_X_pow_sub_C (a^2) (by decide : (2:ℕ) ≠ 0)
  rw [parent,rootMultiplicity_mul (mul_ne_zero X_ne_zero (hn.pow 4).ne_zero),
    row_order_zero,natTrailingDegree_X,rootMultiplicity_eq_zero (by simp [IsRoot,ha])]

theorem Site.source (h : Site P Q a t)
    (hj : localJac 36 54 P Q = MvPolynomial.C J*x K^85) :
    localJac 18 27 (focus 3 2 18 P) (focus 3 2 27 Q) = MvPolynomial.C (2*J)*x K^38 := by
  have he := inward_source h.tie.first h.tie.second hj
  norm_num at he
  rw [map_mul]
  exact he

theorem started (h : Parabolic.Close P i a t) : border P ≠ 0 := by
  intro he
  apply h.start.ne
  rw [Parabolic.near,border_subst,he,zero_comp]

theorem Site.column [CharZero K] (h : Site P Q a t) (hn : J ≠ 0)
    (hj : localJac 36 54 P Q = MvPolynomial.C J*x K^85) :
    Column 2 3 9 38 (focus 3 2 18 P) (focus 3 2 27 Q) (parent a) := by
  have hp := started h.hp
  have hq := started h.hq
  refine ⟨by decide,by decide,by decide,(parent_degree a).1.ne_zero,
    ⟨0,by rw [parent_origin h.an]; decide,by rw [parent_origin h.an,(parent_degree a).2]; decide⟩,
    ⟨_,?_,h.first⟩,⟨_,?_,h.second⟩,_,mul_ne_zero (by norm_num) hn,h.source hj⟩
  · intro he
    apply hp
    rw [h.first,he,map_zero,zero_mul]
  intro he
  apply hq
  rw [h.second,he,map_zero,zero_mul]

theorem frame_expansion (e : Expansion 2 3 Φ) (P Q : Plane K) (z l : K) :
    Φ 18 (frame z l P) (frame z l Q) = frame z l (Φ 18 P Q) := by
  simp only [frame,center,e.move]

theorem frame_source (h : Face 2 3 18 5 18 P Q f J) (z l : K) :
    localJac 36 54 (frame z l P) (frame z l Q) = MvPolynomial.C J*x K^85 := by
  rw [frame,frame,localJac_subst_y]
  have hv : localJac 36 54 (center z P) (center z Q) = MvPolynomial.C J*x K^85 := h.centered z
  simp [hv,shiftY,y]

structure Transport (P Q W : Plane K) (J : K) : Prop where
  low : Bound (inward 3 2) W (-48)
  square : ∃ R, (focus 3 2 27 Q)^2-(focus 3 2 18 P)^3 = x K^2*R
  bracket : ∃ T, localJac 18 16 (focus 3 2 18 P) (focus 3 2 16 W) =
    MvPolynomial.C (2*(2*J))*focus 3 2 27 Q+x K^2*T

theorem descend (h : Site P Q a t) (e : Expansion 2 3 Φ)
    (hw : Φ 18 P Q = x K^76*W)
    (hs : Φ 9 (focus 3 2 18 P) (focus 3 2 27 Q) = x K^38*V)
    (hj : localJac 36 54 P Q = MvPolynomial.C J*x K^85) :
    Transport P Q W J := by
  have ht := e.focus (D := 18) (d := 9) (by decide) h.tie.first h.tie.second
  rw [hw,map_mul,map_pow,show zoom 3 2 (x K) = x K^2 by simp [zoom],← pow_mul,hs,
    ← mul_assoc,← pow_add,show 3*(2*3*9)+38 = 2*76+48 by decide,pow_add,mul_assoc] at ht
  obtain ⟨hl,rfl⟩ := zoom_bound (mul_left_cancel₀
    (pow_ne_zero (2*76) (show x K ≠ 0 from MvPolynomial.X_ne_zero 0)) ht)
  refine ⟨hl,?_,?_⟩
  · obtain ⟨R,hr⟩ := expansion_base e (focus 3 2 18 P) (focus 3 2 27 Q)
    rw [hs] at hr
    exact ⟨x K^36*focus 3 2 16 W-R,by linear_combination -hr⟩
  obtain ⟨T,hT⟩ := correction e (h.source hj)
  rw [hs,show 38 = ((54:ℤ)-16).toNat by decide,localJac_pad (by decide : (16:ℤ) ≤ 54)] at hT
  exact ⟨T,mul_left_cancel₀ (pow_ne_zero _ (show x K ≠ 0 from MvPolynomial.X_ne_zero 0)) hT⟩

theorem Witness.frame_eq (h : Witness P Q W f Φ) (z l : K) :
    Φ 18 (frame z l P) (frame z l Q) = x K^76*frame z l W := by
  rw [frame_expansion h.expansion,h.eqn]
  simp [frame,center]

theorem Witness.carry [CharZero K] [IsAlgClosed K] (h : Witness P Q W f Φ)
    (d : Mothers P Q f J w) (hz : f.rootMultiplicity z = 9)
    (r : Site (frame z l P) (frame z l Q) a t) :
    Transport (frame z l P) (frame z l Q) (frame z l W) J := by
  have hs := frame_source d.toFace z l
  have hc := r.column d.jn hs
  obtain ⟨i,g,hg⟩ := hc.exists_first h.expansion
  have ht : First (Φ 18 (frame z l P) (frame z l Q)) 76 ((border W).comp (X+C z)) :=
    ⟨mt comp_X_add_C_eq_zero_iff.mp h.ne,_,h.frame_eq z l,frame_border W z l⟩
  have he := CommonRow.transport (a := 3) (b := 2) (t := 2*3) (d := 9) (D := 18)
    (by decide) (by decide) hz (parent_degree a).2 ht hg
    (h.expansion.focus (by decide) r.tie.first r.tie.second) h.law (hc.law h.expansion hg)
  obtain rfl : i = 38 := by omega
  obtain ⟨V,hv,_⟩ := hg.eq
  exact descend r h.expansion (h.frame_eq z l) hv hs

end J2.TwinFour
