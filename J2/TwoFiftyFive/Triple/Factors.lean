module

public import J2.TwoFiftyFive.Triple.Selection
public import J2.ClockReduction.Lagrange

/-! # Four multiplicity factors, their differential equation and their local weights -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial ClockReduction

open scoped Classical

variable {ι R : Type*} [CommRing R] {s : Finset ι} {x : ι → R} {i : ι} {m : ι → ℕ}

def part (s : Finset ι) (x : ι → R) (m : ι → ℕ) (k : ℕ) := sites (fibre s m k) x

def bracket (T D L G : Polynomial R) :=
  7*derivative T*D*L*G+3*T*derivative D*L*G-T*D*derivative L*G-5*T*D*L*derivative G

theorem part_monic (s : Finset ι) (x : ι → R) (m : ι → ℕ) (k : ℕ) : (part s x m k).Monic :=
  sites_monic _ _

theorem part_degree [Nontrivial R] (s : Finset ι) (x : ι → R) (m : ι → ℕ) (k : ℕ) :
    (part s x m k).natDegree = num s m k := sites_degree _ _

theorem part_insert (hi : i ∉ s) (x : ι → R) (m : ι → ℕ) (k : ℕ) :
    part (insert i s) x m k =
      if m i = k then (X-C (x i))*part s x m k else part s x m k := by
  unfold part
  by_cases hh : m i = k
  · have he : fibre (insert i s) m k = insert i (fibre s m k) := by
      ext j
      simp only [mem_fibre,Finset.mem_insert]
      by_cases hj : j = i <;> simp [hj,hh]
    rw [he,ite_eq_left hh,sites_insert x (fun h => hi (mem_fibre.mp h).1)]
  have he : fibre (insert i s) m k = fibre s m k := by
    ext j
    simp only [mem_fibre,Finset.mem_insert]
    by_cases hj : j = i <;> simp [hj,hh]
  rw [he,ite_eq_right hh]

set_option maxHeartbeats 600000 in
theorem factored (x : ι → R) (h : ∀ i ∈ s, m i ≤ 3) :
    let f := part s x m
    sites s x = f 3*f 2*f 1*f 0 ∧ numerator s x (sign m) = bracket (f 3) (f 2) (f 1) (f 0) := by
  induction s using Finset.induction_on with
  | empty => simp [bracket,numerator,part,fibre,sites]
  | @insert i s hi ih =>
    obtain ⟨he,hn⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hh := h i (Finset.mem_insert_self ..)
    dsimp only
    rw [sites_insert x hi,numerator_insert x _ hi,he,hn]
    interval_cases hv : m i <;>
      norm_num [part_insert hi,hv,sign,bracket,derivative_mul,map_ofNat] <;> constructor <;> ring

theorem phase_triple (h : ∀ j ∈ s, m j ≤ 3) (x : ι → R) (hi : i ∈ s) (hm : m i = 3) :
    phase s x m i = ((derivative (part s x m 3)).eval (x i))^2 *
      (part s x m 2).eval (x i) ^ 6 * (part s x m 1).eval (x i) ^ 3 := by
  have hp (k : ℕ) : ∏ j ∈ fibre (s.erase i) m k, (x i-x j)^exponent (m j) =
      (part (s.erase i) x m k).eval (x i) ^ exponent k := by
    rw [part,sites,eval_prod,← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [eval_sub,eval_X,eval_C,(mem_fibre.mp hj).2]
  have he : phase s x m i = ∏ k ∈ Finset.range 4,
      (part (s.erase i) x m k).eval (x i) ^ exponent k := by
    have hu := Finset.prod_fiberwise_of_maps_to (s := s.erase i) (t := Finset.range 4)
      (g := m) (fun j hj => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (h j (Finset.mem_of_mem_erase hj))))
        (fun j => (x i-x j)^exponent (m j))
    refine hu.symm.trans (Finset.prod_congr rfl (fun k _ => ?_))
    rw [← hp]
    congr 1
    ext j
    rw [Finset.mem_filter,mem_fibre]
  have hr (k : ℕ) : fibre (s.erase i) m k = (fibre s m k).erase i := by
    ext j
    simp only [mem_fibre,Finset.mem_erase]
    tauto
  have hd : (derivative (part s x m 3)).eval (x i) =
      (part (s.erase i) x m 3).eval (x i) := by
    rw [part,part,hr,sites_derivative x (mem_fibre.mpr ⟨hi,hm⟩),sites_gap]
  have h₀ (k : ℕ) (hk : k ≠ 3) : part (s.erase i) x m k = part s x m k := by
    rw [part,hr,Finset.erase_eq_of_notMem (by simp [mem_fibre,hm,hk.symm])]
    rfl
  rw [he,hd]
  norm_num [Finset.prod_range_succ,exponent,h₀ 2 (by decide),h₀ 1 (by decide)]
  ring

theorem sites_dvd {P : Polynomial R}
    (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i-x j))
    (h : ∀ i ∈ s, P.eval (x i) = 0) : sites s x ∣ P := by
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hn
    exact isCoprime_X_sub_C_of_isUnit_sub (hu i hi j hj hn)
  exact fun i hi => dvd_iff_isRoot.mpr (h i hi)

def amplitudePoly (T D L H : Polynomial R) := H^7*(derivative T)^2*D^6*L^3

theorem Powers.amplitude {a b c : R} (h : Powers s x m a b c)
    (hm : ∀ i ∈ s, m i ≤ 3) (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i-x j)) :
    let f := part s x m
    f 3 ∣ amplitudePoly (f 3) (f 2) (f 1) (C a+C b*X) - C c := by
  dsimp only
  apply sites_dvd (fun i hi j hj => hu i (mem_fibre.mp hi).1 j (mem_fibre.mp hj).1)
  intro i hi
  obtain ⟨hi,he⟩ := mem_fibre.mp hi
  have hv := h.eqn i hi he
  rw [phase_triple hm x hi he] at hv
  simp only [amplitudePoly,eval_sub,eval_C,eval_mul,eval_pow,eval_add,eval_X,mul_assoc] at hv ⊢
  exact sub_eq_zero.mpr hv

end J2.TwoFiftyFive.Triple
