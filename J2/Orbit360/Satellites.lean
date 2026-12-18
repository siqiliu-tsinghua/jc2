module

public import J2.Orbit360.CenterRows
public import J2.Orbit360.Small

/-! # Four simple roots and the singular term of the first quotient -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open ClockReduction
open scoped Classical
variable {γ δ : K} {u : Finset K}

structure Satellites (f : K[X]) (u : Finset K) : Prop where
  count : u.card = 4
  nz : 0 ∉ u
  roots : f.roots.toFinset = insert 0 u
  order : ∀ z ∈ u, f.rootMultiplicity z = 1
  factor : f = X^4*sites u id

theorem Mixed.sites [IsAlgClosed K] (h : Mixed f) (hm : f.Monic) (hd : f.natDegree = 8) :
    ∃ u, Satellites f u := by
  let u := f.roots.toFinset.erase 0
  have hn : 0 ∉ u := Finset.notMem_erase _ _
  have hr : f.roots.toFinset = insert 0 u := (Finset.insert_erase
    ((GD.root_mem hm.ne_zero).mpr (by rw [h.1]; decide))).symm
  have hi (z : K) (hz : z ∈ u) : f.rootMultiplicity z = 1 :=
    le_antisymm (h.2 z (Finset.mem_erase.mp hz).1) ((GD.root_mem hm.ne_zero).mp (Finset.mem_of_mem_erase hz))
  have he : f = X^4*ClockReduction.sites u id := by
    have hh := (IsAlgClosed.splits f).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count,hr,Finset.prod_insert hn] at hh
    simp only [count_roots,h.1,map_zero,sub_zero] at hh
    refine hh.trans (congrArg (X^4*·) (Finset.prod_congr rfl fun z hz => ?_))
    rw [hi z hz,pow_one]; rfl
  have hx := congrArg natDegree he
  rw [hd,natDegree_mul (pow_ne_zero _ X_ne_zero) (sites_monic _ _).ne_zero,
    natDegree_X_pow,sites_degree] at hx
  exact ⟨u,by omega,hn,hr,hi,he⟩

theorem Satellites.unit (h : Satellites f u) : (sites u id).eval 0 ≠ 0 := by
  simp only [sites,eval_prod,eval_sub,eval_X,eval_C,id_eq,Finset.prod_ne_zero_iff]
  exact fun i hi => sub_ne_zero.mpr fun he => h.nz (he.symm ▸ hi)

theorem Satellites.slope (h : Satellites f u) (hz : z ∈ u) :
    eval z (derivative f) = z^4*gap u id z := by
  have he : (sites u id).eval z = 0 := sites_eval id hz
  have he' : eval z (derivative (sites u id)) = gap u id z := sites_derivative id hz
  rw [h.factor,derivative_mul,eval_add,eval_mul,eval_mul,he,mul_zero,zero_add,
    eval_pow,eval_X,he']

variable [CharZero K] [IsAlgClosed K]

structure Voices (u : Finset K) (J : K) (v : K → K) (U : Plane K) : Prop where
  cube : ∀ z ∈ u, 12*v z^3*(z^4*gap u id z)^4 = -J
  moment : ∀ n, 2 ≤ n → n ≤ 4 → entry U n 3 + (∑ z ∈ u, z^(4-n)*v z) = 0

theorem Octic.voices (h : Octic P Q f J γ δ) (hm : Mixed f) (hs : Satellites f u) :
    ∃ U L A v, Core (ang 1 3 12 P) (ang 1 3 16 Q) U L A J ∧ Voices u J v U := by
  obtain ⟨v,hv⟩ := h.trace
  obtain ⟨U,L,A,hc,he⟩ := h.rows hm hv
  refine ⟨U,L,A,v 0,hc,fun z hz => ?_,fun n hn hh => ?_⟩
  · rw [← hs.slope hz]
    exact hv.cube h (hs.order z hz)
  have hw := hv.sum (4-n) (by omega)
  rw [hs.roots,Finset.sum_insert hs.nz,← he (4-n) (by omega),
    show 4-(4-n) = n by omega] at hw
  refine Eq.trans ?_ hw
  exact congrArg (entry U n 3+·) (Finset.sum_congr rfl fun z hz =>
    (hv.weight h (hs.order z hz) (by omega)).symm)

end J2.Orbit360
