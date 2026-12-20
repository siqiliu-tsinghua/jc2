module

public import J2.FourHundred.FifteenThreeCentres
public import J2.Residue.Dilate
import J2.Residue.Prepare

/-! # The surviving entries in the two-centre moment matrices -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ : K}
  {i j l k m n p q d N : ℕ}

variable {D : Plane K} {c : ℕ → ℕ → ℕ → K} {α β : K[X]}

structure Moments (P Q H D : Plane K) (c : ℕ → ℕ → ℕ → K) : Prop where
  read : ∀ p q i, AtIndex Q (H^p*D^q*P^2) 100 512 i (c p q i)
  same : ∀ {p q i v}, i < 512 → AtIndex Q (H^p*D^q*P^2) 100 512 i v → v = c p q i

omit [CharZero K] in
theorem Pair.moments (h : Pair P Q f z J) (H D : Plane K) :
    ∃ c, Moments P Q H D c := by
  have ha (p q i : ℕ) : ∃ v, AtIndex Q (H^p*D^q*P^2) 100 512 i v := by
    obtain ⟨B,R,hr,_⟩ := prepared (P := Q) (m := 100) (N := 512)
      (by rw [h.second]; exact h.monic.pow _) (by rw [h.second,natDegree_pow,h.degree])
      (by decide) (by decide) (H^p*D^q*P^2)
    exact ⟨_,B,R,hr,rfl⟩
  choose c hc using ha
  refine ⟨c,hc,?_⟩
  intro p q i v hi hv
  obtain ⟨u,w,rfl,hu,hw⟩ := h.split hi hv
  obtain ⟨a,b,he,ha,hb⟩ := h.split hi (hc p q i)
  rwa [hu.unique ha hi,hw.unique hb hi]

structure Prices (c : ℕ → ℕ → ℕ → K) : Prop where
  vanish : ∀ {p q i}, p ≤ 10 → q ≤ 2 → 5*i < 106+7*p → i < 24+4*q → c p q i = 0
  two : c 2 2 24 ≠ 0
  seven : c 7 2 31 ≠ 0
  last : ∀ {p}, 2 < p → p ≤ 10 → c 2 0 24 = 0 → c p 0 24 ≠ 0

section
variable (h : Pair P Q f z J) (s : Major P Q z H) (r : Minor P Q D) (t : Moments P Q H D c)
include h s r t
omit [CharZero K]

theorem initial_zero (hp : p ≤ 10) (hq : q ≤ 2)
    (hh : 5*i < 106+7*p) (hl : i < 24+4*q) : c p q i = 0 := by
  obtain ⟨u,w,he,hu,hw⟩ := h.split (by omega) (t.read p q i)
  rw [mul_comm (H^p)] at hu
  have hu' : u = 0 := by
    by_contra e
    exact hl.not_ge (r.lower (by omega) hu e)
  have hw' : w = 0 := by
    by_contra e
    exact hh.not_ge (s.lower hp (by omega) hw e)
  rwa [hu',hw',add_zero,eq_comm] at he

theorem signal (hd : (border D).eval z = z)
    (he : p = 2 ∧ i = 24 ∨ p = 7 ∧ i = 31) : c p 2 i ≠ 0 := by
  obtain ⟨u,w,hw,hu,hw'⟩ := h.split (by omega) (t.read p 2 i)
  rw [mul_comm (H^p)] at hu
  have hu' : u = 0 := by
    by_contra e
    have := r.lower (by decide) hu e
    omega
  obtain ⟨_,v,_,hv⟩ := h.values (H^p*P^2) (i:=i) (by omega)
  have hn : v ≠ 0 := fun e => s.sharp he (e ▸ hv)
  have hc := diff hw' (show Local P Q 75 z (H^p) i v from hv) (z^2)
  rw [show H^p*D^2-MvPolynomial.C (z^2)*H^p = H^p*(D^2-MvPolynomial.C (z^2)) by ring] at hc
  have he' : w-z^2*v = 0 := by
    by_contra e
    have := s.extra (by omega) (by simp [hd]) hc e
    omega
  rw [← hw,hu',zero_add,sub_eq_zero.mp he']
  exact mul_ne_zero (pow_ne_zero _ h.nz) hn

theorem end_column (ha : (border H).eval 0 = -z)
    (hp : 2 < p) (hp' : p ≤ 10) (hc : c 2 0 24 = 0) : c p 0 24 ≠ 0 := by
  obtain ⟨u,w,he,hu,hw⟩ := h.split (by decide) (t.read 2 0 24)
  obtain ⟨v,b,hb,hv,hb'⟩ := h.split (by decide) (t.read p 0 24)
  rw [pow_zero,mul_one] at hu hw hv
  have hn : w ≠ 0 := fun e => s.sharp (Or.inl ⟨rfl,rfl⟩) (e ▸ hw)
  have hu' : u ≠ 0 := by
    intro e
    rw [hc,e,zero_add] at he
    exact hn he
  have hb₀ : b = 0 := by
    by_contra e
    have := s.lower hp' (by decide) hb' e
    omega
  have hd := diff (show Local P Q 25 0 (H^p) 24 v from hv)
    (show Local P Q 25 0 (H^2) 24 u from hu) ((-z)^(p-2))
  have heq := r.extra (by
    simp only [map_sub,map_pow,map_mul,border_C,eval_sub,eval_pow,eval_mul,eval_C,ha]
    rw [← pow_add,Nat.sub_add_cancel hp.le,sub_self]) hd
  rw [← hb,hb₀,add_zero,sub_eq_zero.mp heq]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h.nz)) hu'

theorem prices (ha : (border H).eval 0 = -z) (hd : (border D).eval z = z) : Prices c :=
  ⟨fun hp hq hh hl => initial_zero h s r t hp hq hh hl,
    signal h s r t hd (.inl ⟨rfl,rfl⟩),signal h s r t hd (.inr ⟨rfl,rfl⟩),
    fun hp hp' hc => end_column h s r t ha hp hp' hc⟩

end

end J2.FourHundred.FifteenThree
