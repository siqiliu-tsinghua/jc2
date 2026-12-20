module

public import J2.ThreeNinetyFive.Table
public import J2.Sixfold.Last.Source

/-! # Both ratios on the degree 392 side of slope seven halves -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

structure Input (r : ℕ) (P Q : Plane K) (a c d J : K) : Prop where
  left : Side P r a c d
  right : Side Q 7 a c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac (↑(r*14:ℕ)) 98 P Q = C J*x K^((r+7)*14-5)
  chart : Chart (center a P) (center a Q) r 7 14 5 6

variable [CharZero K]

theorem Input.eq (h : Input r P Q a c d J) (t u : K) :
    jac (out a t u r P) (out a t u 7 Q) = C (-J/(2:ℕ))*offset a u := by
  have he : (r+7)*14-5 = r*14+7*14-5 := by omega
  have he' := h.eqn
  rw [he] at he'
  have hh := h.left.cover.source h.right.cover (by decide) he' (j := 1) rfl
  have hc : jac (x K+C t) (offset a u) = 1 := by simp [jac,offset,x,y]
  rw [out,out,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

variable [IsAlgClosed K]

theorem input5 (h : Branch P Q H z 56 5 7 42 14 7 2 14 5 6) :
    ∃ (U V : Plane K) (a c d J : K), Input 5 U V a c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, Regular F 5 p q ∧ Regular G 7 p q)
    (fun b d => ⟨0,0,original h.leading_left.bound b,original h.leading_right.bound d⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨U,V,a,c,d,J,⟨⟨g.left,g.first⟩,h₁,hh.first⟩,⟨⟨g.right,g.second⟩,h₂,hh.second⟩,
    ha,g.axis.jn,g.axis.equation,hh⟩

theorem input6 (h : Branch P Q H z 56 6 7 42 14 7 2 14 5 6) :
    ∃ (U V : Plane K) (a c d J : K), Input 6 U V a c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, Regular F 6 p q ∧ Regular G 7 p q)
    (fun b d => ⟨0,0,original h.leading_left.bound b,original h.leading_right.bound d⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨U,V,a,c,d,J,⟨⟨g.left,g.first⟩,h₁,hh.first⟩,⟨⟨g.right,g.second⟩,h₂,hh.second⟩,
    ha,g.axis.jn,g.axis.equation,hh⟩


end J2.Sixfold392
