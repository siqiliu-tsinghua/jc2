module

public import J2.SeventeenLink.Move
public import J2.Path.Column

/-! # The parent side and the marked crossing after a common translation -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k b D d u c M g : ℕ}

structure Gap (b d m D c : ℕ) (U V P Q : Plane K) : Prop where
  left : Level (dir 1 d) U (2*b)
  right : Level (dir 1 d) V (3*b)
  nonzero : border U ≠ 0
  degree : (border U).natDegree = 2*b
  order : (border U).rootMultiplicity 0 = 2*m
  equation : ∃ J : K, J ≠ 0 ∧ localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) U V =
    MvPolynomial.C J*x K^(2*D+3*D-c)
  first : zoom d 1 U = x K^(d*(2*m))*P
  second : zoom d 1 V = x K^(d*(3*m))*Q

omit [CharZero K] [IsAlgClosed K] in
theorem Gap.source (h : Gap b d m D c U V P Q) : Source U V (2*D) (3*D) c := by
  obtain ⟨J,_,he⟩ := h.equation
  exact ⟨J,by rw [← Nat.cast_add,Int.toNat_sub]; exact he⟩

set_option maxHeartbeats 650000 in
theorem connect (h : Branch P Q H z g 2 3 M m 3 1 6 2 17)
    (s : PositiveSide P Q L 2 3 g n b M m u 1 l D c)
    (t : Centered P Q 2 3 n b n) (h₀ : 3*b = n)
    (hm : 18 < m) (hb : m < b) (hc : TwoFiftyTwo.seventeenCorners M m)
    (hd : 0 < d) (hu : u = 3+d) (he : D = 6+d*m) (hb' : D = d*b)
    (hl : c*l ≤ D) (hw : d*l < D) (hn : d*(2*m)+(d*(3*m)+100) ≤ 400)
    (ht : D+d+2*(2*D) < 400) :
    ∃ U V P' Q' : Plane K, ∃ f J, Gap b d m D c U V P' Q' ∧
      Seventeen.Marked m P' Q' f J ∧ (∃ w : K, w ≠ 0 ∧ f.rootMultiplicity w = 2) ∧
      ∀ t : K, (border U).rootMultiplicity t = 2*(col L).rootMultiplicity t := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*b:ℕ)) := hT.minimal.horizontal hT.left
  have hq : Top (axis 1) Q (↑(3*b:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨r,R,hr⟩ := fraction hp.bound (by omega) hq.bound
  have hne := hT.top_orders.1
  have hx := pow_ne_zero r hne
  obtain ⟨hN,hord⟩ := propagate h s hm hb hc hd hu he hl hw hn ht hp hr (mul_ne_zero hx hne)
  obtain ⟨p,ht',h₁,h₂⟩ := hT.crossing_shift (hT.only_center t (by omega))
    (by decide : 0 < 3) h₀ hr hx hN hord h.leading_left.bound h.leading_right.bound
  obtain ⟨a,e,J,ha,he',hf⟩ := Cover.face_coordinates h
  have hg := TwoFiftyTwo.seventeen_mark h hm hc (hf.move ht')
  have hU := s.first.bound
  have hV := s.second.bound
  rw [Nat.cast_one] at hU hV
  obtain ⟨u₁,u₂⟩ := hU.parent_gap a (m := 2*m) (d := d) h.leading_left.bound
    (by rw [he]; ring) (by omega)
  obtain ⟨v₁,v₂⟩ := hV.parent_gap e (m := 3*m) (d := d) h.leading_right.bound
    (by rw [he]; ring) (by omega)
  have h₃ := lift_shift p (z^3) u₁ u₂
  have h₄ := lift_shift p (z^3) v₁ v₂
  obtain ⟨α,_,hα,_,hf',_⟩ := s.powers
  rw [Nat.cast_one] at hf'
  obtain ⟨hn₀,hd₀,hz₀⟩ := hU.column_base s.col_ne s.col_degree s.col_zero hα hf'
  unfold columnAt at hn₀ hd₀
  have hp' : (X^d*(p+C (z^3))).eval 0 = 0 := by simp [hd.ne']
  have hd' := mul_ne_zero (C_ne_zero.mpr ha) hn₀
  have hr' : 6+d*m = d*b := he.symm.trans hb'
  refine ⟨_,_,_,_,_,_,⟨limits h₃ (n := 12) ?_ ?_,limits h₄ (n := 18) ?_ ?_,
    ?_,?_,?_,?_,h₃,h₄⟩,hg,⟨-(z^3),neg_ne_zero.mpr (pow_ne_zero 3 h.root_ne),?_⟩,?_⟩
  · rw [translateY,map_mul,subst_C]
    exact (h₁.C_mul a).subst (bound_x _ _) (bound_center (by decide) _)
  · rw [mul_left_comm,mul_left_comm d 2 b]; omega
  · rw [translateY,map_mul,subst_C]
    exact (h₂.C_mul e).subst (bound_x _ _) (bound_center (by decide) _)
  · rw [mul_left_comm,mul_left_comm d 3 b]; omega
  · rw [translateY_border hp',map_mul,border_C]
    exact hd'
  · rw [translateY_border hp',map_mul,border_C,natDegree_C_mul ha]
    exact hd₀
  · rw [translateY_border hp',map_mul,border_C,rootMultiplicity_mul hd',rootMultiplicity_C,zero_add]
    exact hz₀
  · obtain ⟨q,hqn,hj⟩ := s.minimal.keller
    refine ⟨a*e*(-(1:ℤ)*q),by simp [ha,he',hqn],?_⟩
    have hh : (↑(2*D:ℕ)+↑(3*D:ℕ)-((u:ℤ)-1)).toNat = 2*D+3*D-c := by
      have := s.source
      have := s.slope
      omega
    rw [translateY,localJac_subst_y,localJac_scale,column_source hU hV hj,hh]
    simp [along_dy,y,mul_assoc]
  · rw [order_comp hf.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,neg_add_cancel]
    obtain ⟨S,hS⟩ := hf.clock
    have hj := hS.no_resonance 0
    have hZ := h.col_zero
    rw [GD.unit_order h.col_ne] at hj ⊢
    omega
  intro w
  rw [translateY_border hp',map_mul,border_C,rootMultiplicity_mul hd',rootMultiplicity_C,zero_add]
  exact (hU.column_base s.col_ne s.col_degree (z := w) rfl hα hf').2.2

end J2.SeventeenLink
