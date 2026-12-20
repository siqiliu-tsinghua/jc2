module

public import J2.Small360.Kernel
public import J2.Poles.WeightValue
public import J2.MomentOrder.Group
public import J2.Cover.Full

/-! # Moments up to one less than the maximal number of heavy roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Seventh
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {J : K}

open scoped Classical

/-- Numerical bounds for one class of nonsimple roots. -/
structure Test (r s D c B γ k a b d N i l : ℕ) : Prop where
  bp : 0 < B
  gp : 0 < γ
  kp : 0 < k
  heavy : D < c*k
  stop : Sieve.children r s D c k (Sieve.survives r s k) = false
  cop : a.Coprime b
  slope : b*((r+s)*D-c) = a*((r+s)*k-1)
  shift : b*D = a*k+d
  dp : 0 < d
  index : b*i+a*(r*k-1) = a*(s*k)
  size : a*(r*k)+(a*(s*k)+1) ≤ b*N
  wide : i+2*(r*D) < N
  lower : c*r ≤ r*D
  small : (((r*D:ℕ):ℤ)+i-(s*D:ℕ))*r < (r*D:ℕ)
  left : r*D ≤ r*B*γ
  right : s*D ≤ s*B*γ
  reverse : ((γ:ℤ)-c)*(r*B:ℕ) ≤ (r*B*γ-r*D:ℕ)
  count : s*D*(r*B)+l*(r*D) < i*(r*B)+r*D*(r*B)

variable {r s D c B γ k a b d N i l j : ℕ} {P Q R G : Plane K} {f : K[X]}
    {z u v : K} (h : Data r s D c B γ P Q R f J)
    (t : Test r s D c B γ k a b d N i l)
    (hm : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = k)

include h t

theorem terminal (hz : f.rootMultiplicity z = k) :
    ∃ w : K, (∃ A B, EndForm r s k b A B (J2.amplitude f k z) ((b:K)*J/d) ∧
      Amplitude A B w) ∧ ∀ {G : Plane K} {v : K},
      Value (center z P) (center z (G*Q)) (r*k) N i v → v = (border G).eval z*w := by
  have hf := h.toFace
  have hh := hf.chart hz t.heavy
  obtain ⟨U,V,path,g,p⟩ := hh.forced t.stop t.cop t.slope
  obtain ⟨α,T,hT⟩ := path.carry
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hr : 0 < r*k := Nat.mul_pos (by have := h.left; omega) t.kp
  have he : b*((r+s)*D-c)+a = a*(r*k+s*k) := by
    rw [t.slope,← Nat.mul_succ,Nat.succ_eq_add_one,add_mul]
    rw [Nat.sub_add_cancel (by omega)]
  have ha := p.endForm g path h.first h.second (hf.centered z) hF t.shift t.dp he
  rw [← amplitude_factor hF] at ha
  obtain ⟨w,hw⟩ := Small360.amp_exists (ha.da.symm ▸ hr) (initialCol V a b (s*k))
  refine ⟨w,⟨_,_,ha,hw⟩,?_⟩
  intro G v hv
  obtain ⟨R',hR,hh',hdv⟩ := hT.leading hv hr p.ap p.bp p.first p.second
    (d := 0) (by rw [pow_zero,one_mul]) (by rw [t.index,add_zero]) (by simpa using t.size) ha.da
  rw [Minors.test_border p.ap p.bp] at hdv
  exact (Amplitude.of_lead ha.da hr hR hh' hdv).unique (hw.scale _)

include hm

theorem low (hj : j ≤ i) (hz : 0 < f.rootMultiplicity z)
    (hn : f.rootMultiplicity z ≠ k)
    (hw : Value (center z P) (center z (G*Q)) (r*f.rootMultiplicity z) N j v) :
    v = 0 := by
  have hl := (hm z).resolve_right hn
  have hr : 0 < r := by have := h.left; omega
  rw [map_mul] at hw
  apply light (h.source.single.centered z) ((Nat.add_le_add_right hj _).trans_lt t.wide)
    (l := r) (by exact_mod_cast t.lower) _ (Nat.mul_pos hr hz) (by rw [show f.rootMultiplicity z = 1 by omega,mul_one]) hw
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by omega) (by omega)) t.small

theorem early (hj : j < i) (hw : AtIndex P (G*Q) (r*B) N j v) : v = 0 := by
  obtain ⟨w,he,hr⟩ := hw.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by have := h.left; omega) t.bp (by have := t.wide; omega)
  rw [← he]
  refine Finset.sum_eq_zero fun z hz => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hz
  have ht := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases hn : f.rootMultiplicity z = k
  · rw [hn] at ht
    refine weight_early (h.toFace.chart hn t.heavy) t.stop t.cop t.slope ?_
      (by have := t.size; omega) ht
    have hb : 0 < b := by
      by_contra! he
      have := t.shift
      rw [show b = 0 by omega,zero_mul] at this
      have := t.dp
      omega
    rw [← t.index]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hj hb) _
  exact low h t hm hj.le hp hn ht

theorem test (hj : j < l) : AtIndex P (vertical (X^j)*Q) (r*B) N i 0 := by
  have hr : 0 < r := by have := h.left; omega
  have hc : (c:ℤ) ≤ (r*D:ℕ)+(s*D:ℕ) := by
    have := h.bound
    rw [add_mul] at this
    exact_mod_cast this
  have hlt : s*D*(r*B)+(j+1)*(r*D) < i*(r*B)+r*D*(r*B) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans_lt t.count
  refine top_test h.table (Nat.mul_pos hr t.bp) t.gp h.source hc (E' := r*B*γ-r*D)
    (Nat.add_sub_of_le t.left) (F' := s*B*γ-s*D) (Nat.add_sub_of_le t.right)
    t.reverse (natDegree_X_pow _) (monic_X_pow _) hlt ?_
  intro p hp q hq
  have hlt' := Nat.add_le_add_left (Nat.mul_le_mul_right (r*D)
    (show p+1 ≤ j+1 by omega)) (s*D*(r*B))
  have hq' : q*(r*B) < i*(r*B) :=
    Nat.lt_of_add_lt_add_right (hq.trans_lt (hlt'.trans_lt hlt))
  exact ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ =>
    early h t hm (Nat.lt_of_mul_lt_mul_right hq')⟩

theorem moments :
    ∃ w : K → K, InitialMoments (group f k) w l ∧
      ∀ z ∈ group f k, ∃ A B, EndForm r s k b A B (J2.amplitude f k z) ((b:K)*J/d) ∧
        Amplitude A B (w z) := by
  classical
  choose! w hw hs using fun z (hz : f.rootMultiplicity z = k) => terminal h t hz
  refine ⟨w,?_,fun z hz => hw z ((mem_group t.kp).mp hz)⟩
  intro j hj
  obtain ⟨q,he,hq⟩ := (test h t hm hj).root_sum (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by have := h.left; omega) t.bp (by have := t.wide; omega)
  have hp (z : K) (hz : z ∈ f.roots.toFinset) :=
    hq z ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
  have hsub : group f k ⊆ f.roots.toFinset := Finset.filter_subset _ _
  rw [← he,← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hv := hp z (hsub hz)
    have ht := (mem_group t.kp).mp hz
    rw [ht] at hv
    simpa only [border_vertical,eval_X_pow] using (hs z ht hv).symm
  intro z hz hn
  exact low h t hm le_rfl ((GD.root_mem h.monic.ne_zero).mp hz)
    (mt (mem_group t.kp).mpr hn) (hp z hz)

end J2.ThreeNinetyOne.Seventh
