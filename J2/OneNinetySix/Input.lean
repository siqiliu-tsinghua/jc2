module

public import J2.Sixfold.Last.Regular

/-! # Bringing both ends of the 7,2 cover to the 9/4 cut -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open MvPolynomial Cover OneForty Residue Sixfold

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J : K} {e : ℕ}

/-- The start and the lower bound retain the nonzero corner after undoing
the two integral translations. The opposite end remembers two more shifts. -/
structure Side (P : Plane K) (e : ℕ) (a t b c d : K) : Prop where
  cover : Cyclic P 2 (e*7)
  reg : RegularAt P (e*7) c d
  start : Starts (near a t b P) (e*3)
  low : Bound (inward 9 4) (near a t b P) (-(↑(27*e:ℕ):ℤ))

structure Input (P Q : Plane K) (a t b c d J : K) : Prop where
  left : Side P 4 a t b c d
  right : Side Q 7 a t b c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 28 49 P Q = C J*x K^72

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 28 4 7 21 7 7 2 7 5 3) :
    ∃ (U V : Plane K) (a t b c d J : K), Input U V a t b c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, RegularAt F 28 p q ∧ RegularAt G 49 p q)
    (fun v w => ⟨0,0,originalAt h.leading_left.bound v,originalAt h.leading_right.bound w⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨F,G,path,_,tie⟩ := hh.forced (by decide +kernel) (a := 9) (b := 4) (by decide) (by decide)
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  rw [at_center,at_center] at tie
  refine ⟨U,V,a,t,b,c,d,J,⟨⟨g.left,g.first⟩,h₁,?_,tie.first⟩,
    ⟨⟨g.right,g.second⟩,h₂,?_,tie.second⟩,ha,g.axis.jn,g.axis.equation⟩
  · rw [← at_center]; exact hh.first.shift (by simp)
  · rw [← at_center]; exact hh.second.shift (by simp)

theorem Input.source [CharZero K] (g : Input P Q a t b c d J) :
    jac (result a t b 4 P) (result a t b 7 Q) = C (-J/(2:ℕ))*offset a b := by
  have hh := g.left.cover.source g.right.cover (by decide) g.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,offset,x,y]
  rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

structure Region (F : Plane K) (e : ℕ) : Prop where
  outer : Bound (dir 1 2) F (↑(e*7:ℕ))
  inner : Bound (dir 4 (-1)) F e
  corner : entry F e (e*3) ≠ 0

theorem Side.region [CharZero K] (h : Side P e a t b c d) (ha : a ≠ 0) (he : 0 < e) :
    Region (result a t b e P) e := by
  have hr := read_cover h.cover ha (by decide : 1 < 4*2) (n := e) (m := 27*e) (by omega)
    (show zoom (4*2+1) 4 (near a t b P) = _ from zoom_eq (a := 9) (b := 4) h.low)
  refine ⟨h.cover.back_bound.subst ((bound_x _ _).add ((bound_C _ _).mono (by decide)))
    (((bound_y _ _).add ((bound_C _ _).mono (by decide))).add
      ((((bound_x _ _).pow 2).C_mul _).mono (by decide))),hr.bound,?_⟩
  have hw : Bound (inward 9 4) (near a t b P) (-(9*(↑(e*3:ℕ):ℤ))) := by
    convert h.low using 1; omega
  have hd := h.start.column_degree (a := 9) (b := 4) (by decide) (by decide) hw
  rw [show (↑(9:ℕ):ℤ)*(↑(e*3:ℕ)) = ↑(27*e:ℕ) by omega] at hd
  intro hz
  have hh := (hr.entry_iff ha (i := e) (j := e*3) (by rw [wt_dir,idx_left,idx_right]; omega)).mp hz
  rw [← hd] at hh
  rw [Polynomial.coeff_natDegree,Polynomial.leadingCoeff_eq_zero] at hh
  rw [hh,Polynomial.natDegree_zero] at hd
  omega

end J2.OneNinetySix
