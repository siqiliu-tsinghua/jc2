module

public import J2.Simple34.Clock
public import J2.Simple34.Higher
public import J2.RatioMoment.Angle
public import J2.Opposite.Count
public import J2.Poles.EqualPair
public import J2.Residue.RootSum

/-! # The oriented sum at the two fourfold orbits and the origin -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z v J : K}

open scoped Classical
open Opposite

variable {a b : K} {w : K → K}

omit [CharZero K] [IsAlgClosed K] in
theorem fourth_derivative (hf : f = X*((X^4-C a)*(X^4-C b))) (hz : z^4 = a) :
    eval z (derivative f) = 4*a*(a-b) := by
  rw [hf]
  simp [derivative_mul,derivative_pow,hz]
  linear_combination 4*(a-b)*hz

theorem fourth_sum (ho : Orbits f L 4 1) (ha : a ∈ L.roots.toFinset)
    (hf : f = X*((X^4-C a)*(X^4-C b)))
    (hv : ∀ z ∈ f.roots.toFinset, 36*w z*(eval z (derivative f))^2 = J) :
    36*(∑ z ∈ (f.roots.toFinset.erase 0).filter (fun z => z^4 = a), w z)*
      (4*a*(a-b))^2 = 4*J := by
  rw [Finset.mul_sum,Finset.sum_mul]
  have hx (z : K) (hz : z ∈ (f.roots.toFinset.erase 0).filter fun z => z^4 = a) :
      36*w z*(4*a*(a-b))^2 = J := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    rw [← fourth_derivative hf he]
    exact hv z (Finset.mem_erase.mp hm).2
  rw [Finset.sum_congr rfl hx,Finset.sum_const,ho.fiber ha,nsmul_eq_mul]
  norm_num

theorem four_cancel (ho : Orbits f L 4 1) (hl : masses L = [1,1])
    (hm : f.Monic) (hd : f.natDegree = 9) {S : K[X]} (hc : Clock 11 3 f S 1)
    (hn : J ≠ 0) (hw : ∑ z ∈ f.roots.toFinset, w z = 0)
    (hv : ∀ z ∈ f.roots.toFinset, 36*w z*(eval z (derivative f))^2 = J) : False := by
  have hm' : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hm
    exact hm
  have hd' : L.natDegree = 1+1 := by rw [← masses_total,hl]; decide
  obtain ⟨a,b,hab,ha,hb,hL⟩ := equal_pair hm' hd' (by decide) (by
    intro z hz
    have he := (masses_mem L).mpr ⟨z,(GD.root_mem ho.ne).mpr hz,rfl⟩
    simpa [hl] using he)
  rw [pow_one,pow_one] at hL
  have ha' := (GD.root_mem ho.ne).mpr (show 0 < L.rootMultiplicity a by omega)
  have hb' := (GD.root_mem ho.ne).mpr (show 0 < L.rootMultiplicity b by omega)
  have ht : L.roots.toFinset = {a,b} := by
    ext z
    rw [Multiset.mem_toFinset,mem_roots ho.ne]
    simp [IsRoot,hL,sub_eq_zero]
  have hf : f = X*((X^4-C a)*(X^4-C b)) := by
    rw [ho.split,hL,pow_one,map_mul,map_sub,map_sub,expand_X,expand_C,expand_C]
  have ha'' : a*b ≠ 0 := by
    intro he
    apply ho.nz
    simp [hL,he]
  have he := clock_gap hc hd (a := -(a+b)) (b := a*b)
    (by rw [hf,map_neg,map_add,map_mul]; ring) ha''
  have hmz : (0:K) ∈ f.roots.toFinset := (GD.root_mem ho.full_ne).mpr
    (by rw [ho.order_zero]; decide)
  have h₀ := hv 0 hmz
  rw [show eval 0 (derivative f) = a*b by simp [hf,derivative_mul]] at h₀
  have h₁ := fourth_sum ho ha' hf hv
  have h₂ := fourth_sum ho hb' (hf.trans (by rw [mul_comm (X^4-C a)])) hv
  have hmap (z : K) (hz : z ∈ f.roots.toFinset.erase 0) : z^4 ∈ L.roots.toFinset := by
    obtain ⟨h₀,hz⟩ := Finset.mem_erase.mp hz
    rw [GD.root_mem ho.ne,← ho.order h₀]
    exact (GD.root_mem ho.full_ne).mp hz
  rw [← Finset.sum_erase_add _ _ hmz,
    ← Finset.sum_fiberwise_of_maps_to (g := fun z : K => z^4) hmap,ht,
    Finset.sum_pair hab] at hw
  apply he
  apply mul_left_cancel₀ hn
  linear_combination 144*(a*b)^2*(a-b)^2*hw - 4*(a-b)^2*h₀ - b^2*h₁/4 - a^2*h₂/4

theorem fours (h : Face 3 4 3 11 9 P Q f J)
    (ho : Orbits f L 4 1) (hl : masses L = [1,1])
    (hv : AtIndex P (Q^2) 27 120 10 0) : False := by
  obtain ⟨w,hw,hh⟩ := hv.root_sum (r := 3) (m := 9) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  obtain ⟨S,hS⟩ := h.clock
  apply four_cancel ho hl h.monic h.degree hS
    (show 3*J/4 ≠ 0 by simp [h.jn]) hw
  intro z hz
  have hx : f.IsRoot z := (mem_roots ho.full_ne).mp (Multiset.mem_toFinset.mp hz)
  have hr : f.rootMultiplicity z = 1 := by
    by_cases he : z = 0
    · rw [he,ho.order_zero]
    have hp := (GD.root_mem ho.full_ne).mp hz
    rw [ho.order he] at hp ⊢
    have hm := (masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hp,rfl⟩
    simpa [hl] using hm
  have ht := hh z hx
  rw [hr,map_pow] at ht
  obtain ⟨_,_,_,_,s,hd,hv',hdiv,hu⟩ := RatioMoment.angle (p := 1) (q := 2) h hr
    (by decide) (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
    (d := 4) rfl (by decide) (by decide) (i := 10) rfl (N := 120) (by decide)
    (v := w z) (by simpa using ht)
  rw [hu rfl] at s
  simpa using second s (by simp [h.jn]) hd (by simpa using hv') (by simpa using hdiv)

end J2.Simple34
