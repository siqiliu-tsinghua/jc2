module

public import J2.OneNinetySix.Scale

/-! # The cubic and octic on the same reciprocal 7,2 cover -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.First
open MvPolynomial Cover OneForty Residue Sixfold OneNinetySix

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J : K}

structure Input (P Q : Plane K) (a t b c d J : K) : Prop where
  left : Side P 3 a t b c d
  right : Side Q 8 a t b c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 21 56 P Q = C J*x K^72

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 28 3 8 21 7 7 2 7 5 3) :
    ∃ (U V : Plane K) (a t b c d J : K), Input U V a t b c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, RegularAt F 21 p q ∧ RegularAt G 56 p q)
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
    jac (result a t b 3 P) (result a t b 8 Q) = C (-J/(2:ℕ))*offset a b := by
  have hh := g.left.cover.source g.right.cover (by decide) g.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,offset,x,y]
  rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

structure Table (P Q : Plane K) (c d t D E J : K) : Prop where
  left : Shape P 3 c d
  right : Shape Q 8 c d
  source : localJac 3 8 P Q = C J*(drift t c d^2+C D*x K^8+C E*x K^9)

structure Actual (P Q : Plane K) (c d t D E J : K) : Prop extends Table P Q c d t D E J where
  jn : J ≠ 0
  en : E ≠ 0

theorem Input.flip_source [CharZero K] (h : Input P Q a t b c d J) :
    localJac 3 8 (flip 4 3 (result a t b 3 P)) (flip 4 8 (result a t b 8 Q)) =
      C (-J/(2:ℕ)) * (x K^9 + C (β a b)*x K^8 + C (a^2)⁻¹*y K^2) := by
  have he := reindex_mixed (h.left.region h.an (by decide)).bound
    (h.right.region h.an (by decide)).bound
  let j := -J/(2:ℕ)
  have hm : -((-1:ℤ):Plane K)*y K*jac (result a t b 3 P) (result a t b 8 Q) =
      monomial (idx 0 2) j + monomial (idx 0 1) (j*β a b) +
      monomial (idx 2 1) (j*(a^2)⁻¹) := by
    rw [h.source,monomial_pair,monomial_pair,monomial_pair]
    simp only [j,offset,idx_left,idx_right,map_mul,Int.cast_neg,Int.cast_one]
    ring
  rw [hm,map_add,map_add,reindex_term,reindex_term,reindex_term] at he
  refine he.trans ?_
  simp only [wt_mixed,idx_left,idx_right]
  change C j*(x K^9*y K^0)+C (j*β a b)*(x K^8*y K^0)+C (j*(a^2)⁻¹)*(x K^0*y K^2) = _
  rw [map_mul,map_mul,pow_zero,pow_zero]
  unfold j
  ring

theorem Input.actual [CharZero K] (h : Input P Q a t b c d J) :
    ∃ (F G : Plane K) (u v w D E j : K), Actual F G u v w D E j := by
  obtain ⟨r,U,V,L,hv⟩ := Sixfold.Last.prepare a t b c d 2
  let k := Sixfold.Last.tail a t b c d
  let A := a^2
  have hn : A ≠ 0 := pow_ne_zero _ h.an
  refine ⟨_,_,c,k,t,β a b*A,A,(-J/(2:ℕ))*A⁻¹,
    ⟨h.left.shape h.an (by decide) hv,h.right.shape h.an (by decide) hv,?_⟩,
    by simp [h.jn,hn],hn⟩
  have hD : pderiv 1 (drift t c k) = 1 := by simp [drift,x,y]
  rw [moved,moved,localJac_subst_y,hD,mul_one,h.flip_source]
  simp only [map_mul,map_add,map_pow,subst_x,subst_y,subst_C]
  have hc : C A⁻¹*C A = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  change C (-J/(2:ℕ))*(x K^9+C (β a b)*x K^8+C A⁻¹*drift t c k^2) = _
  linear_combination -(C (-J/(2:ℕ))*(x K^9+C (β a b)*x K^8))*hc

variable {D E v : K}

theorem Table.scale (g : Table P Q c d t D E J) (u : K) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Table (dilate u v a P) (dilate u v b Q) (c*u^3/v) (d*u^2/v) (t*u^4/v)
      (D*u^8/v^2) (E*u^9/v^2) (a*b*v^3*J) := by
  refine ⟨g.left.scale u hv ha,g.right.scale u hv hb,?_⟩
  have hd : subst (C u*x K) (C v*y K) (drift t c d) =
      C v*drift (t*u^4/v) (c*u^3/v) (d*u^2/v) := by
    simp only [drift,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    rw [mul_add,mul_add,mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,
      ← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    simp only [map_mul,map_pow]
    ring
  rw [localJac_dilate_eq,g.source]
  simp only [map_mul,map_add,map_pow,subst_C,subst_x,hd]
  have hD : C v^2*C (D*u^8/v^2) = (C D*C u^8 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  have hE : C v^2*C (E*u^9/v^2) = (C E*C u^9 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  linear_combination -C a*C b*C v*C J*x K^8*hD - C a*C b*C v*C J*x K^9*hE

structure MonicPair (P Q : Plane K) (c d t D E J : K) : Prop extends Actual P Q c d t D E J where
  p : entry P 0 3 = 1
  q : entry Q 0 8 = 1

theorem Actual.monic (g : Actual P Q c d t D E J) :
    ∃ (U V : Plane K) (j : K), MonicPair U V c d t D E j := by
  have ha := inv_ne_zero g.left.lead
  have hb := inv_ne_zero g.right.lead
  have ht := g.toTable.scale 1 one_ne_zero ha hb
  simp only [one_pow,mul_one,div_one] at ht
  refine ⟨_,_,_,⟨ht,mul_ne_zero (mul_ne_zero ha hb) g.jn,g.en⟩,?_,?_⟩
  · simp [entry_dilate,g.left.lead]
  · simp [entry_dilate,g.right.lead]

structure Setup (P Q : Plane K) (c d t D E J : K) (o : Bool) : Prop
    extends MonicPair P Q c d t D E J where
  second : entry P 0 2 = if o then 1 else 0
  small : o = false → entry P 0 1 = 1

theorem MonicPair.first (g : MonicPair P Q c d t D E J) : entry P 0 1 ≠ 0 := by
  have hh := congrArg border g.source
  rw [border_localJac] at hh
  have he : GD.theta 8 3 (border P) (border Q) = Polynomial.C (-J)*Polynomial.X^3 := by
    have ha : 3 * border P * Polynomial.derivative (border Q) -
        Polynomial.derivative (border P) * (8*border Q) = Polynomial.C J*Polynomial.X^2 := by
      simpa [drift] using hh
    unfold GD.theta GD.radial
    norm_num
    linear_combination -Polynomial.X*ha
  have ht := GD.theta_sum 8 3 (border P) (border Q) 3
  rw [he,Polynomial.coeff_C_mul_X_pow] at ht
  have hp : (border P).coeff 0 = 0 := by rw [border_coeff,← entry]; exact g.left.bottom (by decide)
  have hq : (border Q).coeff 0 = 0 := by rw [border_coeff,← entry]; exact g.right.bottom (by decide)
  have hr : (border Q).coeff 1 = 0 := by rw [border_coeff,← entry]; exact g.right.bottom (by decide)
  intro hz
  have hz' : (border P).coeff 1 = 0 := by rw [border_coeff]; exact hz
  apply g.jn
  simpa [Finset.sum_range_succ,hp,hq,hr,hz'] using ht

theorem MonicPair.normalize [IsAlgClosed K] (g : MonicPair P Q c d t D E J) :
    ∃ (U V : Plane K) (a b l G H j : K) (o : Bool), Setup U V a b l G H j o := by
  obtain ⟨v,o,hv,hv₁,hv₂⟩ : ∃ (v : K) (o : Bool), v ≠ 0 ∧
      entry P 0 2 = v * (if o then 1 else 0) ∧ (o = false → entry P 0 1 = v^2) := by
    by_cases he : entry P 0 2 = 0
    · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (entry P 0 1) (by decide : 0 < 2)
      exact ⟨v,false,fun e => g.first (by rw [← hv,e]; simp),by simp [he],fun _ => hv.symm⟩
    exact ⟨_,true,he,by simp,by simp⟩
  have ha := inv_ne_zero (pow_ne_zero 3 hv)
  have hb := inv_ne_zero (pow_ne_zero 8 hv)
  have ht := g.toTable.scale 1 hv ha hb
  simp only [one_pow,mul_one] at ht
  refine ⟨_,_,_,_,_,_,_,_,o,⟨⟨ht,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hv)) g.jn
  · exact div_ne_zero g.en (pow_ne_zero _ hv)
  · simp [entry_dilate,g.p,hv]
  · simp [entry_dilate,g.q,hv]
  · rw [entry_dilate,hv₁]
    field_simp
  · intro he
    rw [entry_dilate,hv₂ he]
    field_simp

end J2.TwoTwentyFour.First
