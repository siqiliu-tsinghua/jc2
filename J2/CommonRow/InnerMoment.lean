module

public import J2.CommonRow.InnerBox
public import J2.RatioMoment.Ramified
public import J2.Residue.LevelZero
import J2.Residue.SelectRational
import J2.Residue.WeightedKill
import J2.Residue.CarryPowers
import J2.Residue.Passage

/-! # Transporting vanishing moments through a ramified inward change of variables -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q U V H Z : Plane K} {z J α β : K} {f : K[X]}
    {m n r s w v a d e k b B D g u l c M i q : ℕ}

theorem Inner.power (h : Inner a v (r*B) P U) (p : ℕ) :
    Inner a v (p*r*B) (P^p) (U^p) := by
  rw [mul_assoc]
  refine ⟨h.width.inward_power _,?_⟩
  obtain ⟨α,ha,hα⟩ := h.link
  refine ⟨α^p,pow_ne_zero _ ha,?_⟩
  rw [map_pow,map_pow,← hα,mul_pow,focus,focus,Nat.cast_mul,
    show -((a:ℤ)*(p*↑(r*B:ℕ))) = (p:ℤ)*(-((a:ℤ)*↑(r*B:ℕ))) by ring,Nat.cast_one,h.width.reindex_pow]

variable [CharZero K] [IsAlgClosed K] {j N p : ℕ}

/-- The outer level gives zero and all other roots are too small to
contribute.  Read the selected term in the ramified inner variables. -/
theorem transfer (hp : Level (dir 1 a) P (r*b)) (hq : Level (dir 1 a) Q (s*b))
    (h₁ : Inner a v (r*B) P U) (h₂ : Inner a v (s*B) Q V)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < B) (hB : B < b)
    (hf : border P = f^r) (hnz : f ≠ 0) (hd : f.natDegree = b) (hz : f.rootMultiplicity 0 = B)
    (hs : RationalSource P (y K^j*Q) (r*D) (s*D) c)
    (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hc : c*l ≤ D) (hpow : (r*D+k-s*D)*l < D)
    (hi : (j+s*b)*a < k+(r*b-1)*a) (hk : v*i+a*(j+s*B) = 1*k+a*(r*B-1))
    (hn : k+2*(r*D) < N) (hm : a*(r*B)+(a*(j+s*B)+v*M) ≤ 1*N) :
    AtIndex (ramify v U) (ramify v (y K^j*V)) (r*B) (v*M) (v*i) 0 := by
  have hl := Nat.mul_pos hr hb
  have hh := Nat.mul_lt_mul_of_pos_left hB hr
  have hb : Level (dir 1 a) (y K^j*Q) (j+s*b) :=
    (((bound_y _ _).pow _).mul hq).mono (by rw [Nat.cast_add,add_mul])
  have hd : (border P).natDegree = r*b := by rw [hf,natDegree_pow,hd]
  have hne : border P ≠ 0 := by rw [hf]; exact pow_ne_zero _ hnz
  obtain ⟨T,R,hw,he⟩ := above_level hp hb hne hd (hl.trans hh) ha (N := N) hi
  have ht (x : K) : (border T).rootMultiplicity x = r*f.rootMultiplicity x := by
    rw [hw.full_order (by omega) hne hd,hf,order_pow hnz]
  have hw' := hw.select_rational (z := 0) (by rw [ht,hz]) hl hh hn hs (by
    intro t hne _
    rw [ht]
    have h₀ := ho t hne
    constructor
    · norm_cast
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left r ((Nat.mul_le_mul_left c h₀).trans hc)
    · have h₁ : (↑(r*D:ℕ):ℤ)+k-↑(s*D:ℕ) ≤ ↑(r*D+k-s*D:ℕ) := by omega
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg _)) ?_
      exact_mod_cast (show (r*D+k-s*D)*(r*f.rootMultiplicity t) < r*D by
        rw [mul_left_comm]
        exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left _ h₀).trans_lt hpow) hr))
  have hv : Value P (y K^j*Q) (r*B) N k 0 := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hw'
  obtain ⟨α,hα,hp⟩ := h₁.link
  obtain ⟨β,hβ,hq⟩ := h₂.link
  have hrm : RatioMoment.Ramified a 1 (r*B) (s*B) P Q (ramify v U) (ramify v V) :=
    ⟨ha,by decide,hl,h₁.width,h₂.width,α,β,hα,hβ,hp.symm,hq.symm⟩
  obtain ⟨_,_,h₁⟩ := hrm.descend hv hk hm
  rw [mul_zero] at h₁
  simpa only [map_mul,map_pow,ramify_y] using h₁

theorem Joined.rational (h : Joined r s D c b a v B P Q U V f) (hp : 0 < p)
    (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hc : c*l ≤ D) (hpow : (p*r*D+k-q*s*D)*l < D)
    (hi : (j+q*s*b)*a < k+(p*r*b-1)*a) (hk : v*i+a*(j+q*s*B) = 1*k+a*(p*r*B-1))
    (hn : k+2*(p*r*D) < N) (hm : a*(p*r*B)+(a*(j+q*s*B)+v*M) ≤ 1*N) :
    AtIndex (ramify v (U^p)) (ramify v (y K^j*V^q)) (p*r*B) (v*M) (v*i) 0 := by
  obtain ⟨J,g⟩ := h.outer
  have hs : PowerSource P (y K^j*Q^q) (r*D) (s*D*q) c :=
    ⟨Q,s*D,q,dvd_mul_left _ _,rfl,g.source⟩
  refine transfer (f := f) ?_ ?_ (h.first.power p) (h.second.power q)
    (Nat.mul_pos hp (Nat.zero_lt_of_lt g.left)) h.ap h.bp h.less ?_ g.monic.ne_zero g.degree
    h.zero ?_ ho hc hpow hi hk hn hm
  · rw [mul_assoc]; exact level_pow h.left p
  · rw [mul_assoc]; exact level_pow h.right q
  · rw [map_pow,g.first,mul_comm p, pow_mul]
  · rw [mul_assoc p r D,mul_comm q s,mul_right_comm s q D]
    exact hs.denominator hp

theorem Joined.moment (h : Joined r s D c b a v B P Q U V f)
    (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hc : c*l ≤ D) (hpow : (r*D+k-s*D)*l < D)
    (hi : (j+s*b)*a < k+(r*b-1)*a) (hk : v*i+a*(j+s*B) = 1*k+a*(r*B-1))
    (hn : k+2*(r*D) < N) (hm : a*(r*B)+(a*(j+s*B)+v*M) ≤ 1*N) :
    AtIndex (ramify v U) (ramify v (y K^j*V)) (r*B) (v*M) (v*i) 0 := by
  have he := h.rational (p := 1) (q := 1) (i := i) (j := j) (k := k) (M := M) (N := N)
    (by decide) ho hc
  simp only [one_mul,pow_one] at he
  exact he (by simpa only [one_mul] using hpow) hi (by simpa only [one_mul] using hk) hn
    (by simpa only [one_mul] using hm)

end J2.CommonRow
