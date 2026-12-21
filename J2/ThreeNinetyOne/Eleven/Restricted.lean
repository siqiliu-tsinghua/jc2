module

public import J2.ThreeNinetyOne.Eleven.TwoSource
public import J2.ThreeNinetyOne.Eleven.Minor

/-! # Normalization at a root of multiplicity five or six -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


theorem grade.second (hh : grade h n a) (u v z : K) :
    grade (secondDrive h u v z) (n+2)
      (((8*(n:K)-40)*(8*(n:K)-44)*v^2-2*z*((n:K)-5))*a) := by
  have hg := ((hh.move 6 1 u v).move 6 0 u v).sub
    (((hh.radial.sub (hh.scale 5)).shift 2).scale (2*z))
  convert hg using 1
  · simp only [secondDrive,drive₂,map_ofNat]
  push_cast
  ring

variable [CharP K 7]

theorem Response.top (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (hj : J ≠ 0) (hd : h.natDegree = n) (hl : 6 ≤ n) (hu : n ≤ 8) :
    2*z = ((n:K)-2)*v^2 := by
  have hx := hr.exact_second (hd.le.trans hu)
  have ds := hr.ds
  have dr := hr.dr
  have dh := (GD.radial_le h).trans hd.le
  have ht : (h*s-GD.radial h*r).natDegree < (n+2)+37 := by
    apply lt_of_le_of_lt (b:=n+38) _ (by omega)
    compute_degree
    omega
  have he := coeff_eq_zero_of_natDegree_lt ht
  have hg : grade h n h.leadingCoeff := ⟨hd.le,by rw [← hd]; rfl⟩
  rw [hx,mul_assoc,coeff_C_mul,coeff_X_pow_mul,(hg.second u v z).2] at he
  have hn : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun hz => by
    rw [hz,natDegree_zero] at hd; omega)
  have hw := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hj)).resolve_right hn
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero K 7
  have h₁ : 8*(n:K)-40 = (n:K)-5 := by linear_combination ((n:K)-5)*h₇
  have h₂ : 8*(n:K)-44 = (n:K)-2 := by linear_combination ((n:K)-6)*h₇
  rw [h₁,h₂] at hw
  have hh := char_ne (K:=K) (n-5) (by omega)
  rw [Nat.cast_sub (show 5 ≤ n by omega),Nat.cast_ofNat] at hh
  apply mul_left_cancel₀ hh
  linear_combination -hw

def quad (b c : K) := 1+C b*X+C c*X^2

structure Restricted (h : K[X]) (z : K) : Prop where
  mean : missingMean (-drift 6 1 1 1 h*h^6) z
  first : minor h (secondDrive h 1 1 z) 1 = 0
  second : minor h (secondDrive h 1 1 z) 2 = 0

theorem TestRow.scaled (x : TestRow h u v z)
    (hr : Response 7 37 38 h r s (secondDrive h u v z) J) (hj : J ≠ 0)
    (hu : u ≠ 0) (ha : a ≠ 0) (hv : v = a*u) :
    Restricted (Good.dilate a⁻¹ h) ((u⁻¹*a⁻¹)^2*z) := by
  have hb := pow_ne_zero 2 (inv_ne_zero hu)
  have hm := x.center.scale 1 u⁻¹ a⁻¹
  have hh := hr.scale 1 1 a⁻¹ hb
  rw [← second_scaled] at hh
  have hh' : u⁻¹*a⁻¹*v = 1 := by rw [hv]; field_simp
  rw [inv_mul_cancel₀ hu,hh',map_one,one_mul] at hm hh
  have hj' : 1*(J*(a⁻¹)^37/(u⁻¹)^2) ≠ 0 := by
    exact mul_ne_zero one_ne_zero (div_ne_zero
      (mul_ne_zero hj (pow_ne_zero _ (inv_ne_zero ha))) hb)
  have h₀ : (Good.dilate a⁻¹ h).coeff 0 = 1 := by rw [coeff_dilate,x.unit,pow_zero,mul_one]
  exact ⟨hm.short h₀,hh.minor_zero h₀ hj' (by decide),hh.minor_zero h₀ hj' (by decide)⟩

theorem TestRow.normalize [IsAlgClosed K] (ha : a ≠ 0) (ht : t.coeff 0 = 1)
    (hd : t.natDegree ≤ 2) (hl : 1 ≤ t.natDegree) (hn : t.eval (place a) ≠ 0)
    (hk : k = 5 ∨ k = 6) (x : TestRow (L a^k*t) u v z) :
    ∃ b c z' : K, 1-b+c ≠ 0 ∧ (c = 0 ↔ t.natDegree = 1) ∧ (b ≠ 0 ∨ c ≠ 0) ∧
      2*z' = (k:K)+t.natDegree-2 ∧ Restricted (L (1:K)^k*quad b c) z' := by
  obtain ⟨r,s,J,hr,hj⟩ := x.second
  have hj' := Response.two_source ha ht hd hl hn hk hr hj
  have hp : PoleAt (L a^k*t) a k :=
    PoleAt.make ha rfl (LogRow.trivial t) (by omega) ((GD.radial_le t).trans (by omega)) hn
  have hv := hp.moves ha (char_ne _ (by omega)) (char_ne_one _ (by omega) (by omega)) hr hj' x.unit
  have he : (L a^k*t).natDegree = k+t.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (linear_ne _)) (ne_zero ht),natDegree_pow,lin_nat ha,mul_one]
  have hz := hr.top hj' he (by omega) (by omega)
  rw [hv,Nat.cast_add] at hz
  have hu : u ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero] at hv
    rw [h₀,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
    exact (x.active.resolve_left (not_not.mpr h₀)).resolve_left (not_not.mpr hv)
      ((mul_eq_zero.mp hz).resolve_left (char_ne 2 (by decide)))
  have ht' := x.scaled hr hj' hu ha hv
  have hx : Good.dilate a⁻¹ (L a) = L (1:K) := by
    rw [linear,linear,map_add,map_one,map_mul,dilate_C,dilate_X,← mul_assoc,← map_mul,
      mul_inv_cancel₀ ha]
  let p := Good.dilate a⁻¹ t
  have h₀ : p.coeff 0 = 1 := by unfold p; rw [coeff_dilate,ht,pow_zero,mul_one]
  have hh : p = quad (p.coeff 1) (p.coeff 2) := expand_quad h₀ ((dilate_degree ..).trans hd)
  rw [map_mul,map_pow,hx] at ht'
  refine ⟨p.coeff 1,p.coeff 2,(u⁻¹*a⁻¹)^2*z,?_,?_,?_,?_,?_⟩
  · have he' : p.eval (-1) = t.eval (place a) := by
      change (t.comp (C a⁻¹*X)).eval (-1) = _
      rw [eval_comp,eval_mul,eval_C,eval_X,place,mul_neg_one]
    rw [← he',hh,quad,eval_add,eval_add,eval_one,eval_mul,eval_C,eval_X,
      eval_mul,eval_C,eval_pow,eval_X] at hn
    convert hn using 1
    ring
  · change (Good.dilate _ _).coeff 2 = 0 ↔ _
    rw [coeff_dilate,mul_eq_zero,or_iff_left (pow_ne_zero _ (inv_ne_zero ha))]
    exact ⟨fun hz' => by
      by_contra hw
      have ht₂ : t.natDegree = 2 := by omega
      rw [← ht₂] at hz'
      exact leadingCoeff_ne_zero.mpr (ne_zero ht) hz',
      fun e => coeff_eq_zero_of_natDegree_lt (by omega)⟩
  · by_contra! hz'
    have he' : t.coeff 1 = 0 ∧ t.coeff 2 = 0 := by
      simp only [p,coeff_dilate,mul_eq_zero,or_iff_left (pow_ne_zero _ (inv_ne_zero ha))] at hz'
      exact hz'
    have ht' := expand_quad ht hd
    simp only [he'.1,he'.2,map_zero,zero_mul,add_zero] at ht'
    rw [ht',natDegree_one] at hl
    omega
  · field_simp
    linear_combination hz
  rw [← hh]
  exact ht'

end J2.ThreeNinetyOne.Eleven
