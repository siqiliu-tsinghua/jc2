module

public import J2.ThreeSixes.Centers

/-! # The nonzero third-order amplitude on the weight-two face -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G D E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J r s v γ : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] in
theorem Frame.flux (h : Frame P Q f J z a d)
    (he : Q^2-P^3 = x K^40*(MvPolynomial.C c*P)+x K^45*E) :
    localJac 20 15 P E = MvPolynomial.C (2*J)*x K*Q := by
  have hj : localJac 20 30 P Q = MvPolynomial.C J*x K^46 := h.face.equation
  have h₂ := localJac_pow 20 30 P Q 2
  have h₃ := localJac_pow 20 20 P P 3
  norm_num only [Nat.cast_ofNat,show (2:ℤ)*30 = 60 by decide,
    show (3:ℤ)*20 = 60 by decide] at h₂ h₃
  have hh : localJac 20 60 P (Q^2-P^3) = MvPolynomial.C (2*J)*x K^46*Q := by
    rw [localJac_sub,h₂,h₃,show localJac 20 20 P P = 0 by unfold localJac; ring,
      hj,map_mul,map_ofNat]
    ring
  have hr := FourSix.remove (P := P) (Q := Q^2-P^3) (n := 1) (q := 40) (E := 20) (F := 60)
    (by decide) c
  rw [pow_one,hh,he,add_sub_cancel_left] at hr
  have ht := localJac_pad (T := 60) (F := 15) (by decide) 20 P E
  rw [show ((60:ℤ)-15).toNat = 45 by decide] at ht
  rw [ht] at hr
  apply mul_left_cancel₀ (pow_ne_zero 45 (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  rw [hr];ring

theorem Frame.layers (h : Frame P Q f J z 0 d)
    (he : Q^2-P^3 = x K^40*(MvPolynomial.C c*P)+x K^45*E)
    (hen : border E ≠ 0) (ho : (border E).rootMultiplicity 0 = 3) :
    ∃ p g : K[X], Layer 2 1 20 P 12 p ∧ Layer 2 1 15 E 9 g ∧
      p.natDegree = 4 ∧ g.natDegree = 3 ∧ RowRel 12 9 p g := by
  have hp : Bound (inward 2 1) P (-8) := by simpa using h.low
  have hq : Bound (inward 2 1) Q (-12) := by simpa using h.high
  have hs : Starts P 4 := Double.Column.starts h.face.first h.face.monic.ne_zero h.roots.origin
  have hj : Starts E 3 := ⟨hen,by rwa [row_order_zero] at ho⟩
  let p := initialCol P 2 1 4
  have hd : p.natDegree = 4 := hs.column_degree (by decide) (by decide) hp
  have hl : Layer 2 1 20 P 12 p := ⟨hs.top (a := 2) (b := 1) hp,(hp.border_reindex 1).symm⟩
  obtain ⟨B,g,hg⟩ := layer_exists 2 1 15 (show E ≠ 0 from fun hz => hen (by rw [hz,map_zero]))
  have hB : 9 ≤ B := by
    have := hg.top.bound _ hj.mem
    rw [wt_inward,idx_left,idx_right] at this
    omega
  have hr : RowRel 12 B p g := by
    have hb := ((bound_x K (inward 2 1)).C_mul (2*J)).mul hq
    rw [inward_zero] at hb
    have hh := hl.bracket hg
    rw [h.flux he,hb.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at hh
    exact hh
  have he' := hr.degrees (by decide) (hl.ne (by decide)) (hg.ne (by decide)) (by omega)
  rw [hd] at he'
  have := FourSix.profile_degree hg
  obtain rfl : B = 9 := by omega
  exact ⟨_,_,hl,hg,hd,by omega,hr⟩

theorem Frame.second_layer [IsAlgClosed K] (h : Frame P Q f J z 0 d)
    (he : Q^2-P^3 = x K^40*(MvPolynomial.C c*P)+x K^45*E)
    (hen : border E ≠ 0) (ho : (border E).rootMultiplicity 0 = 3) :
    ∃ (U T : Plane K) (b r s : K), r ≠ 0 ∧ s ≠ 0 ∧ zoom 2 1 P = x K^8*U ∧
      zoom 2 1 E = x K^6*T ∧ border U = C r*(X+C b)^4 ∧ border T = C s*(X+C b)^3 := by
  obtain ⟨p,g,hp,hg,hd,hl,hr⟩ := h.layers he hen ho
  have hn := hp.ne (by decide)
  have ht := hg.ne (by decide)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (n := 0) (by omega))
  have := hr.orders (by decide) hn ht (by omega) u
  have := (rootMultiplicity_pos hn).mpr hu
  have := order_le_degree p u
  obtain ⟨r,hr',hr⟩ := full_multiplicity hn hd (z := u) (by omega)
  obtain ⟨s,hs',hs⟩ := full_multiplicity ht hl (z := u) (by omega)
  refine ⟨_,_,-u,r,s,hr',hs',zoom_eq (a := 2) (b := 1) (m := 8) hp.top.bound,
    zoom_eq (a := 2) (b := 1) (m := 6) hg.top.bound,?_,?_⟩
  · simpa [sub_eq_add_neg] using ((hp.top.bound.border_reindex 1).trans hp.row).trans hr
  simpa [sub_eq_add_neg] using ((hg.top.bound.border_reindex 1).trans hg.row).trans hs

end J2.ThreeSixes
