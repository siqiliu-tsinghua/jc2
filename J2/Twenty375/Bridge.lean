module

public import J2.Twenty375.Geometry

/-! # Clock and amplitude ratios in a common normalization -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable {w₁ w₂ m₁ m₂ v₁ v₂ p₁ p₂ y₁ y₂ : K}

def edge (x : K) := (x-1)/x

def ratio (p q : K) := edge p*edge q

structure Bridge (p q J m₁ m₂ v₁ v₂ : K) : Prop where
  jn : J ≠ 0
  first : Signal m₁ J v₁
  second : Signal m₂ J v₂
  distance : m₁ = -ratio p q * m₂
  choice : let x := (v₁/m₁)/(v₂/m₂)
           x = 1 ∨ x = edge p/edge q ∨ x = edge q/edge p
  face : ∃ F S : K[X], F.Monic ∧ F.natDegree = 20 ∧ Clock 3 5 F S 1 ∧
    CoupledNines.Orders F 1 p q 9 1

private theorem edge_eq (ha : a ≠ b) (hu : b ≠ u) :
    edge ((u-b)/(a-b)) = (a-u)/(b-u) := by
  unfold edge
  have hb := sub_ne_zero.mpr ha
  have hc := sub_ne_zero.mpr hu
  have hd := sub_ne_zero.mpr hu.symm
  field_simp
  ring

private theorem division (h₂ : m₂ ≠ 0)
    (hx : y₁ ≠ 0) (hy : y₂ ≠ 0)
    (hm : m₁ = -(y₁*y₂)*m₂) (hv : v₁/v₂ = -(w₁/w₂))
    (hh : w₁/w₂ = y₁*y₂ ∨ w₁/w₂ = y₁^2 ∨ w₁/w₂ = y₂^2) :
    let x := (v₁/m₁)/(v₂/m₂)
    x = 1 ∨ x = y₁/y₂ ∨ x = y₂/y₁ := by
  dsimp only
  have he : (v₁/m₁)/(v₂/m₂) = (w₁/w₂)/(y₁*y₂) := by
    rw [div_div_div_comm,hv,hm,mul_div_cancel_right₀ _ h₂,neg_div_neg_eq]
  rw [he]
  rcases hh with h|h|h
  · exact .inl (by rw [h,div_self (mul_ne_zero hx hy)])
  · exact .inr (.inl (by rw [h]; field_simp))
  exact .inr (.inr (by rw [h]; field_simp))

private theorem Pattern.distance (h : Pattern f a b u v) :
    amplitude f 9 a = -ratio ((u-b)/(a-b)) ((v-b)/(a-b))*amplitude f 9 b := by
  obtain ⟨_,_,hc,hd⟩ := h.sep
  have hh := h.factor
  rw [h.pair,mul_pow] at hh
  have ha : f = (X-C a)^9*((X-C b)^9*((X-C u)*(X-C v))) := by rw [hh]; ring
  have hb : f = (X-C b)^9*((X-C a)^9*((X-C u)*(X-C v))) := by rw [hh]; ring
  rw [amplitude_factor ha,amplitude_factor hb,ratio,edge_eq h.ab hc,edge_eq h.ab hd]
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  have hu := sub_ne_zero.mpr hc
  have hv := sub_ne_zero.mpr hd
  rw [show b-a = -(a-b) by ring]
  field_simp

theorem bridge [CharZero K] [IsAlgClosed K] (h : Fixed P Q f z J a b) :
    ∃ p q j m₁ m₂ v₁ v₂ : K, Bridge p q j m₁ m₂ v₁ v₂ := by
  obtain ⟨U,V,g,j,α,β,hg,hl⟩ := h.next
  obtain ⟨R,hr⟩ := hg.lift
  obtain ⟨hn,hd⟩ := hr.degree hg hl h
  obtain ⟨a,b,u,v,s⟩ := hg.positions hn
  have h₁ := hr.signal hg s.left
  have h₂ := hr.signal hg s.right
  have hu : (derivative (mark g)).eval a = a-b := by rw [s.pair,derivative_mul]; simp
  have hv : (derivative (mark g)).eval b = b-a := by rw [s.pair,derivative_mul]; simp
  rw [hu] at h₁
  rw [hv] at h₂
  refine ⟨_,_,j,_,_,_,_,hg.jn,h₁,h₂,s.distance,?_,s.normalize hg⟩
  have h₃ := hr.ratio hg s hd
  obtain ⟨ha,hb,hc,hd'⟩ := s.sep
  refine division h₂.1 ?_ ?_ s.distance ?_ ?_
    (w₁ := (coeffX R 6).eval a) (w₂ := (coeffX R 6).eval b)
  · rw [edge_eq s.ab hc]
    exact div_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hc)
  · rw [edge_eq s.ab hd']
    exact div_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hd')
  · rw [div_div_div_comm,show b-a = -(a-b) by ring,show (-(a-b))^3 = -((a-b)^3) by ring]
    have hx := pow_ne_zero 3 (sub_ne_zero.mpr s.ab)
    rw [div_neg,div_self hx,div_neg,div_one]
  · rw [edge_eq s.ab hc,edge_eq s.ab hd']
    exact h₃


theorem main [CharZero K] [IsAlgClosed K]
    (close : ∀ {p q j m₁ m₂ v₁ v₂ : K}, Bridge p q j m₁ m₂ v₁ v₂ → False)
    (h : Branch P Q H z 125 2 3 100 25 5 1 25 4 20) : False := by
  obtain ⟨U,V,f,w,t,g⟩ := input h
  obtain ⟨_,_,_,_,hf⟩ := g.fix
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := bridge hf
  exact close hh

end J2.Twenty375
