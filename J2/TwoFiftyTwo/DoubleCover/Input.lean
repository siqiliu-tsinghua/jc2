module

public import J2.TwoFiftyTwo.DoubleCover.Integer
public import J2.OneNinetySix.Reverse

/-! # The degree six and nine tables from the two quarter-slope orbits -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial Cover OneForty Residue Sixfold OneNinetySix

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J : K}

structure Input (P Q : Plane K) (a t b c d J : K) : Prop where
  left : OneNinetySix.Side P 6 a t b c d
  right : OneNinetySix.Side Q 9 a t b c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 42 63 P Q = C J*x K^100
  corner : entry (result a t b 6 P) 2 2 ≠ 0

variable [CharZero K]

theorem corner (h : OneNinetySix.Side P 6 a t b c d) (ha : a ≠ 0)
    (hf : (border (Cluster.focus 9 4 18 (near a t b P))).rootMultiplicity 0 = 2) :
    entry (result a t b 6 P) 2 2 ≠ 0 := by
  have hr := read_cover h.cover ha (by decide : 1 < 4*2) (n := 6) (m := 162) rfl
    (show zoom (4*2+1) 4 (near a t b P) = _ from zoom_eq (a := 9) (b := 4) h.low)
  intro hz
  have hh := (hr.entry_iff ha (i := 2) (j := 2) (by rw [wt_dir,idx_left,idx_right]; decide)).mp hz
  have hn : border (Cluster.focus 9 4 18 (near a t b P)) ≠ 0 := by
    intro he
    rw [he,Polynomial.rootMultiplicity_zero] at hf
    contradiction
  rw [row_order_zero] at hf
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn (by rw [hf]; exact hh)

theorem input [IsAlgClosed K] (h : Branch P Q H z 84 2 3 63 21 7 2 21 5 9) :
    ∃ (U V : Plane K) (a t b c d J : K), Input U V a t b c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, RegularAt F 42 p q ∧ RegularAt G 63 p q)
    (fun v w => ⟨0,0,originalAt h.leading_left.bound v,originalAt h.leading_right.bound w⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,hh,hv⟩ := twenty_four h g
  obtain ⟨F,G,S,L,path,_,tie,_,s,ho,_⟩ := ramified hh hv
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  rw [at_center,at_center] at tie s
  have hl : OneNinetySix.Side U 6 a t b c d :=
    ⟨⟨g.left,g.first⟩,h₁,by rw [← at_center]; exact hh.first.shift (by simp),tie.first⟩
  have hr : OneNinetySix.Side V 9 a t b c d :=
    ⟨⟨g.right,g.second⟩,h₂,by rw [← at_center]; exact hh.second.shift (by simp),tie.second⟩
  refine ⟨U,V,a,t,b,c,d,J,hl,hr,ha,g.axis.jn,g.axis.equation,corner hl ha ?_⟩
  obtain ⟨hm,_,⟨α,hα,hp⟩,_⟩ := s.normalized tie
  rw [hp,Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hα)
    (pow_ne_zero _ hm.ne_zero)),Polynomial.rootMultiplicity_C,order_pow hm.ne_zero,ho.order_zero]

theorem Input.source (g : Input P Q a t b c d J) :
    jac (result a t b 6 P) (result a t b 9 Q) = C (-J/(2:ℕ))*offset a b := by
  have hh := g.left.cover.source g.right.cover (by decide) g.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,offset,x,y]
  rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

end J2.TwoFiftyTwo.DoubleCover
