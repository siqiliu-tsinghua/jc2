module

public import J2.OneNinetySix.Scale

/-! # Reading the 25/11 cut on the reciprocal double cover -/

@[expose] public section
noncomputable section
namespace J2.QuarticEleven
open MvPolynomial Cover OneForty OneNinetySix Sixfold Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J : K} {e : ℕ}

structure Tight (P : Plane K) (e : ℕ) (a t b c d : K) : Prop extends
    OneNinetySix.Side P e a t b c d where
  deep : Bound (inward 25 11) (near a t b P) (-((75*e:ℕ):ℤ))

theorem loose (h : Bound (inward 25 11) P (-((75*e:ℕ):ℤ))) :
    Bound (inward 9 4) P (-((27*e:ℕ):ℤ)) := by
  intro i hi
  have hh := h i hi
  rw [wt_inward] at hh ⊢
  omega

structure Input (P Q : Plane K) (a t b c d J : K) : Prop where
  left : Tight P 4 a t b c d
  right : Tight Q 11 a t b c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 28 77 P Q = C J*x K^100

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 28 4 11 21 7 7 2 7 5 3) :
    ∃ (U V : Plane K) (a t b c d J : K), Input U V a t b c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, RegularAt F 28 p q ∧ RegularAt G 77 p q)
    (fun v w => ⟨0,0,originalAt h.leading_left.bound v,originalAt h.leading_right.bound w⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨F,G,path,_,tie⟩ := hh.forced (by decide +kernel) (a := 25) (b := 11) (by decide) (by decide)
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  rw [at_center,at_center] at tie
  refine ⟨U,V,a,t,b,c,d,J,⟨⟨⟨g.left,g.first⟩,h₁,?_,loose tie.first⟩,tie.first⟩,
    ⟨⟨⟨g.right,g.second⟩,h₂,?_,loose tie.second⟩,tie.second⟩,ha,g.axis.jn,g.axis.equation⟩
  · rw [← at_center]; exact hh.first.shift (by simp)
  · rw [← at_center]; exact hh.second.shift (by simp)

theorem Input.source [CharZero K] (g : Input P Q a t b c d J) :
    jac (result a t b 4 P) (result a t b 11 Q) = C (-J/(2:ℕ))*offset a b := by
  have hh := g.left.cover.source g.right.cover (by decide) g.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,offset,x,y]
  rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

theorem Tight.support [CharZero K] (h : Tight P e a t b c d) (ha : a ≠ 0) (he : 0 < e)
    (u v : K) :
    Bound (inward 1 3) (moved t u v e (result a t b e P)) (-(e:ℤ)) := by
  have hr := read_cover h.cover ha (by decide : 3 < 11*2) (n := 2*e) (m := 75*e) (by omega)
    (show zoom (11*2+3) 11 (near a t b P) = _ from zoom_eq (a := 25) (b := 11) h.deep)
  have hb : Bound (inward 1 3) (flip 4 e (result a t b e P)) (-(e:ℤ)) := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := reindex_hit hi
    have hh := hr.bound _ hm
    rw [wt_dir] at hh
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg
      (sub_nonneg.mpr ((h.region ha he).bound _ hm)),flipDir,wt_mixed]
    norm_num at hh ⊢
    omega
  exact hb.subst (bound_x _ _)
    ((((bound_y _ _).sub ((((bound_x _ _).pow 4).C_mul _).mono (by decide))).add
      ((((bound_x _ _).pow 3).C_mul _).mono (by decide))).add
      ((((bound_x _ _).pow 2).C_mul _).mono (by decide)))

end J2.QuarticEleven
