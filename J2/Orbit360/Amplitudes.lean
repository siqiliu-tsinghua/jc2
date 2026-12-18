module

public import J2.Orbit360.AngleRoot

/-! # Normalized simple-site amplitudes and their three moments -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F f D : K[X]}
    {J γ δ ρ η a b c s z : K} {u : Finset K} {v : K → K}
    {i j k l m n p q r : ℕ}
open ClockReduction
open scoped Classical

def mass (u : Finset K) (i : K) := ∏ j ∈ u.erase i, j/(j-i)

def factors {ι : Type*} (u : Finset ι) (r : ι → K) := ∏ i ∈ u, (1-C (r i)*X)

def moment {ι : Type*} (u : Finset ι) (r d v : ι → K) (n : ℕ) :=
  ∑ i ∈ u, d i*v i*r i^n

structure Amplitudes (u : Finset K) (ρ J : K) (v : K → K) (U : Plane K) : Prop where
  cube : ∀ i ∈ u, 12*v i^3 = J*mass u i
  values : ∀ n, 2 ≤ n → n ≤ 4 → entry U n 3 = moment u (ρ/·) (mass u) v n

theorem mass_gap (hz : z ∈ u) :
    mass u z * z * gap u id z = -(sites u id).eval 0 := by
  rw [sites_split id hz,eval_mul,eval_sub,eval_X,eval_C,id_eq,zero_sub,neg_mul,neg_neg,
    mass,gap,mul_right_comm]
  rw [← Finset.prod_mul_distrib,sites,eval_prod,mul_comm _ z]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [id_eq,id_eq,eval_sub,eval_X,eval_C,zero_sub,← neg_sub j z,mul_neg,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Finset.mem_erase.mp hj).1)]

theorem normalize_sites (hs : Satellites f u) (ρ : K) :
    C ((sites u id).eval 0)⁻¹*Good.dilate ρ (sites u id) = factors u (ρ/·) := by
  apply mul_left_cancel₀ (C_ne_zero.mpr hs.unit)
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hs.unit,map_one,one_mul]
  rw [sites,eval_prod,map_prod,map_prod,factors,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i ≠ 0 := fun e => hs.nz (e ▸ hi)
  rw [map_sub,Good.dilate_X,Good.dilate_C,eval_sub,eval_X,eval_C,id_eq,zero_sub,map_neg]
  have h : C i*C (ρ/i) = C ρ := by rw [← map_mul,mul_div_cancel₀ _ hi']
  linear_combination (-X)*h

theorem amplitudes (hs : Satellites f u) (h : Voices u J v U) (ρ η : K) :
    let s := (sites u id).eval 0
    ∃ v', Amplitudes u ρ (s⁻¹^7*η^9*J) v' (dilate ρ η s⁻¹ U) := by
  let s := (sites u id).eval 0
  have hs' : s ≠ 0 := hs.unit
  let w := fun i => v i*i^5*gap u id i*s⁻¹^2*η^3
  refine ⟨w,fun i hi => ?_,fun n hn hm => ?_⟩
  · have hx := h.cube i hi
    have hy : mass u i*i*gap u id i = -s := mass_gap hi
    unfold w
    have h₀ : i ≠ 0 := fun e => hs.nz (e ▸ hi)
    have h₁ : gap u id i ≠ 0 := by intro he; rw [he,mul_zero] at hy; exact hs' (neg_eq_zero.mp hy.symm)
    change _ = s⁻¹^7*η^9*J*mass u i
    field_simp
    apply mul_left_cancel₀ (mul_ne_zero h₀ h₁)
    linear_combination s*η^9*hx-J*η^9*hy
  have he : entry U n 3 = -(∑ i ∈ u, i^(4-n)*v i) := eq_neg_of_add_eq_zero_left (h.moment n hn hm)
  rw [entry_dilate,he,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,moment]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hy : mass u i*i*gap u id i = -s := mass_gap hi
  have h₀ : i ≠ 0 := fun e => hs.nz (e ▸ hi)
  unfold w
  rw [pow_sub₀ _ h₀ hm,div_pow]
  change -(s⁻¹*_*_) = _
  field_simp
  linear_combination -ρ^n*η^3*v i*hy

theorem Octic.normalized [CharZero K] [IsAlgClosed K] (h : Octic P Q f J γ δ)
    (hm : Mixed f) (hs : Satellites f u) (hd : x K^4 ∣ Q^3-P^4) (ρ : K) :
    ∃ E G U L A J D z p e v, Profile E G U L A J (factors u (ρ/·)) D ∧
      Lead E G J z p e ∧ Amplitudes u ρ J v U := by
  obtain ⟨U,L,A,D,v,hp,hv⟩ := h.profile hm hs hd
  obtain ⟨η,_,hh⟩ := hp.normalize h.jn hs.unit
  obtain ⟨z,p,e,hl⟩ := hh ρ
  obtain ⟨v',hv'⟩ := amplitudes hs hv ρ η
  have h' := hp.scale ρ η ((sites u id).eval 0)⁻¹
  rw [normalize_sites hs] at h'
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,h',hl,hv'⟩

end J2.Orbit360
