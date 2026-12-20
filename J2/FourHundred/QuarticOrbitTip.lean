module

public import J2.Residue.MomentTranslate
public import J2.Residue.WeightedChild
public import J2.Poles.Forced
import J2.Poles.JetGap
import J2.GD.Positive.Theta

/-! # Detecting the first weighted moment at the inner triple point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private theorem linear_jet {A B : K[X]} (h : GD.Terminal 2 5 3 5 4 A B f g a b)
    (hl : GD.Jet 1 2 2 f L) : L.coeff 1 ≠ 0 := by
  intro hz
  have hd : f.natDegree = 1 := by
    obtain ⟨c,hc,he⟩ := h.bracket
    have hw := GD.theta_le 5 2 f g
    rw [he,natDegree_C_mul hc,natDegree_X_pow] at hw
    have := h.small.low
    have := h.large.low
    omega
  have hf := leadingCoeff_ne_zero.mpr (show f ≠ 0 from fun e => by
    rw [e,natDegree_zero] at hd; contradiction)
  have he := X_pow_dvd_iff.mp hl.agree 1 (by decide)
  rw [coeff_sub,pow_one,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => L.coeff i*L.coeff j)] at he
  rw [← coeff_natDegree,hd] at hf
  simp [Finset.sum_range_succ,hz,hf] at he

omit [IsAlgClosed K] in
theorem tip (h : Chart P Q 2 5 8 4 3) (t : Tie P Q 2 5 3 13 5)
    (hv : Value (P^2) (y K^1*Q) 12 128 13 0) : False := by
  obtain ⟨J,hJ,e⟩ := h.monic_end t (δ:=1) rfl (by decide) rfl
    (by decide) (by decide) (by decide)
  obtain ⟨F,G,r⟩ := e.compress hJ (by decide) (by decide) t.bp (q:=4) rfl
  obtain ⟨L,hL,_⟩ := GD.jet_truncate 1 r.rp (by decide : 0 < 1+1) r.jet.base
  have hh : Value (P^2) (y K^1*Q^1) (2*(2*3)) 128 13 0 := by rwa [pow_one Q]
  have u := hh.weighted_child (by decide) t.ap t.bp (t.first.inward_power 2)
    t.second (j:=0) rfl (M:=1) (by decide)
  have hp : (initialCol P 13 5 (2*3)).natDegree = 2*3 := h.first.column_degree t.ap t.bp t.first
  have hq : (initialCol Q 13 5 (5*3)).natDegree = 5*3 := h.second.column_degree t.ap t.bp t.second
  have hb : border (focus 13 5 (2*(2*3)) (P^2)) = initialCol P 13 5 (2*3)^2 :=
    t.first.initial_power 2
  obtain ⟨R,hR,hr,hdiv⟩ := u.read_zero (by decide) (by decide)
    (by rw [hb,natDegree_pow,hp])
  rw [zero_mul] at hr
  rw [hb,map_mul,map_pow,border_y,map_pow] at hdiv
  have ha : initialCol P 13 5 (2*3) ≠ 0 := by
    intro hz; rw [hz,natDegree_zero] at hp; contradiction
  have hn : border (focus 13 5 (5*3) Q) ≠ 0 := by
    change initialCol Q 13 5 (5*3) ≠ 0
    intro hz; rw [hz,natDegree_zero] at hq; contradiction
  obtain ⟨T,hT,ht,hU⟩ := GD.unit_remainder (pow_ne_zero 2 ha)
    (mul_ne_zero (pow_ne_zero 1 X_ne_zero) (pow_ne_zero 1 hn)) hR hr hdiv
  have ua (A : K[X]) : GD.unitLeading (A^2) = GD.unitLeading A ^ 2 := by
    rw [GD.unitLeading,GD.unitLeading,leadingCoeff_pow,← inv_pow,map_pow,mul_pow]
  have ub (B : K[X]) : GD.unitLeading (X^1*B^1) = X^1*GD.unitLeading B^1 := by
    rw [pow_one,pow_one,pow_one,GD.unitLeading,GD.unitLeading,leadingCoeff_mul,
      leadingCoeff_X,one_mul,mul_assoc]
  rw [ua,ub] at hU
  exact linear_jet r hL (r.missing (p:=1) (j:=2) (w:=1) (d:=1)
    (by decide) (by decide) (by decide) rfl rfl hT ht hU hL)

omit [CharZero K] [IsAlgClosed K] in
theorem lower {a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hv : Value P (y K^p*G*Q) m N i v)
    (he : b*i+a*(m-1) < a*p+a*n) (hn : a*m+(a*p+a*n) ≤ b*N) : v = 0 := by
  by_contra hu
  refine (not_le_of_gt he) (hv.zoom_min hu hm ha hb hp ?_ hn)
  rw [← Nat.cast_mul] at hq
  rw [map_mul,map_mul,map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,
    mul_pow,← pow_mul,zoom_eq hq,pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)

theorem triple (h : Chart P Q 2 5 8 4 3) :
    ∃ U V, Shifts 2 5 4 3 P Q U V ∧ Chart U V 2 5 8 4 3 ∧ Tie U V 2 5 3 13 5 :=
  h.forced (by decide +kernel) (by decide) rfl

theorem low (h : Chart P Q 2 5 8 4 3) (hi : i < 11)
    (hv : Value (P^2) (G*Q) 12 128 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := triple h
  obtain ⟨α,T,hg⟩ := path.carry_powers
  have u := hg 2 1 (G:=G) (m:=12) (N:=128) (i:=i) (v:=v)
    (by decide) (by rwa [pow_one])
  rw [pow_one] at u
  exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
    (p:=0) (G:=_) (by simpa only [pow_zero,one_mul] using u) (by omega) (by decide)

theorem triple_linear (h : Chart P Q 2 5 8 4 3) (hi : 0 < i) (hi' : i ≤ 13)
    (hp : Before (P^2) Q 12 128 i 1)
    (hv : Value (P^2) (y K^1*Q) 12 128 i v) : v = 0 ↔ i < 13 := by
  obtain ⟨U,V,path,g,t⟩ := triple h
  have u := hp.along (by omega) hi (by decide) path le_rfl le_rfl hv
  constructor
  · rintro rfl
    by_contra! hn
    obtain rfl : i = 13 := by omega
    exact tip g t u
  · intro hlt
    exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
      (p:=1) (G:=1) (by rwa [mul_one]) (by omega) (by decide)

end J2.FourHundred.QuarticOrbit
