module

public import J2.ThreeEightyNine.Jet.Interpolate

/-! # Ordering the two labels and converting the polar evaluations to weights -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c x y z u v w q t d e r s m : K} {L W : K[X]}
variable {F N E : K[X]} {J i j k : K}

def Angle (i : K) := i^2-3*i+3 = 0

theorem same_two (hi : Angle i) (hj : Angle j) (hk : Angle k)
    (hij : i ≠ j) (hik : i ≠ k) : j = k := by
  unfold Angle at *
  have h₁ : i+j-3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hij)
    linear_combination hi-hj
  have h₂ : i+k-3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hik)
    linear_combination hi-hk
  linear_combination h₁-h₂

open scoped Classical in
theorem order {S : Finset K} {P : K → K → Prop} (hS : S.card = 3)
    (h : ∀ a ∈ S, ∃ i, Angle i ∧ P a i) :
    ∃ a b c i k, S = {a,b,c} ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
       Angle i ∧ Angle k ∧ P a i ∧ P b i ∧ P c k := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨i,hi,ha⟩ := h a (by simp)
  obtain ⟨j,hj,hb⟩ := h b (by simp)
  obtain ⟨k,hk,hc⟩ := h c (by simp)
  by_cases hij : i = j
  · subst j
    exact ⟨a,b,c,i,k,rfl,hab,hbc,hac.symm,hi,hk,ha,hb,hc⟩
  by_cases hik : i = k
  · subst k
    exact ⟨a,c,b,i,j,by rw [Finset.pair_comm b],hac,hbc.symm,hab.symm,hi,hj,ha,hc,hb⟩
  have hEq := same_two hi hj hk hij hik
  subst k
  exact ⟨b,c,a,j,i,by rw [Finset.insert_comm a b,Finset.pair_comm a],hbc,hac.symm,hab,
    hj,hi,hb,hc,ha⟩

theorem angle_alt (hi : Angle i) (hj : Angle j) : alt (4-3*i) (4-3*j) = 0 := by
  let A := 4-3*i
  let B := 4-3*j
  unfold Angle at hi hj
  have ha : A^2+A+7 = 0 := by dsimp [A]; linear_combination 9*hi
  have hb : B^2+B+7 = 0 := by dsimp [B]; linear_combination 9*hj
  change alt A B = 0
  unfold alt
  linear_combination 7*(B+A-1)*(hb-ha) - A*hb + B*ha

theorem alt_smul (a b x : K) : alt (x*a) (x*b) = x^3*alt a b := by unfold alt; ring

structure Sample (F L N : K[X]) (J m a i : K) : Prop where
  ne : N.eval a ≠ 0
  cube : 4*L.eval a*N.eval a^3 = -m^4
  square : 48*J*N.eval a^2 = 13*(4-3*i)*m^7*(derivative F).eval a
  slope : 5*(derivative F).eval a*L.eval a*(derivative N).eval a =
    -(2*(derivative (derivative F)).eval a*L.eval a+
      3*(derivative F).eval a*(derivative L).eval a)*N.eval a

theorem Sample.localize (h : Sample (cubic a b c) L N J m a i)
    (hx : N.eval a = grad a b c*x) (y z : K) :
    (48*J)*sqVal a b c x = (13*m^7)*(4-3*i) ∧
    4*cubVal a b c x L = -m^4 ∧ eqSlope a b c x y z (offset a b c x y z N) L = 0 := by
  have hg : grad a b c ≠ 0 := fun h0 => h.ne (by rw [hx,h0,zero_mul])
  have hs := h.square
  have hl := h.slope
  rw [grad_at,hx] at hs
  rw [grad_at,curv_at,hx] at hl
  refine ⟨?_,?_,?_⟩
  · change (48*J)*(grad a b c*x^2) = _
    apply mul_left_cancel₀ hg
    linear_combination hs
  · have hc := h.cube
    rw [hx] at hc
    unfold cubVal
    unfold grad at hc
    linear_combination hc
  apply mul_left_cancel₀ hg
  unfold grad curv at hl
  unfold grad eqSlope offset
  linear_combination hl

theorem weight_exists (hab : a ≠ b) (hac : a ≠ c) (hn : N.eval a ≠ 0) :
    ∃ x ≠ (0:K), N.eval a = grad a b c*x := by
  have hg : grad a b c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  exact ⟨_,div_ne_zero hn hg,(mul_div_cancel₀ _ hg).symm⟩

theorem assemble [CharZero K] (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hn : J ≠ 0)
    (hi : Angle i) (hk : Angle k)
    (ha : Sample (cubic a b c) L N J m a i)
    (hb : Sample (cubic a b c) L N J m b i)
    (hc : Sample (cubic a b c) L N J m c k)
    (h : cubic a b c ^ 2 ∣ (X-C s)*N-E) (hd : E.natDegree ≤ 2) :
    ∃ x y z u v w, x ≠ 0 ∧ Packet a b c x y z u v w L := by
  obtain ⟨x,hx,h₁⟩ := weight_exists hab hca.symm ha.ne
  obtain ⟨y,_,h₂⟩ := weight_exists hbc hab.symm hb.ne
  obtain ⟨z,_,h₃⟩ := weight_exists hca hbc.symm hc.ne
  obtain ⟨uv,uw,vw⟩ := offsets hab hbc hca h₁ h₂ h₃ h hd
  rw [cyclic] at hb hc
  rw [cyclic] at hc
  obtain ⟨sa,ca,da⟩ := ha.localize h₁ y z
  obtain ⟨sb,cb,db⟩ := hb.localize h₂ z x
  obtain ⟨sc,cc,dc⟩ := hc.localize h₃ x y
  have hJ : 48*J ≠ 0 := mul_ne_zero (by norm_num) hn
  refine ⟨x,y,z,_,_,_,hx,mul_left_cancel₀ hJ (sb.trans sa.symm),?_,
    mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) (cb.trans ca.symm),
    mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) (cc.trans ca.symm),da,db,dc,uv,uw,vw⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hJ)
  rw [← alt_smul,sa,sc,alt_smul,angle_alt hi hk,mul_zero,mul_zero]

end J2.ThreeEightyNine.Jet
