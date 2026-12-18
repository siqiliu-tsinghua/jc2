module

public import J2.Seven348.Input
public import J2.PureSevens.Angle
public import J2.Poles.Angle
public import J2.Poles.GroupMoments
public import J2.Minors.Allocation
public import J2.Minors.Tilt

/-! # The order-four row on a column of degree forty-eight -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}

variable {v : K} {T : ℕ → Plane K}
open OneSixtyEight.Seven Check Minors

abbrev Moments (P Q : Plane K) (T : ℕ → Plane K) :=
  ∀ j, Residue.Table P (y K^j*Q) (T j) 48 (j+72) 5

theorem angular (h : Pair P Q R f J)
    (hz : f.rootMultiplicity z = 7)
    (hv : Value (center z P) (center z Q) 14 128 4 v) :
    amplitude f 7 z ≠ 0 ∧ ∃ σ, Frame σ ∧ value σ 257 = value σ 263 ∧
      v^17*(amplitude f 7 z)^3*(value σ 101*value σ 197)^4 = J^4*value σ 257^17 := by
  obtain ⟨g,he,hg⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  rw [amplitude_factor he]
  obtain ⟨A,B,R,hf,hr,ht,hd⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 1) (b := 2) (d := 1) (by decide +kernel) (by decide)
    rfl rfl (by decide) rfl (by decide) he hv
  norm_num at hf
  obtain ⟨p,q,hq⟩ := hf.compress (mul_ne_zero (by norm_num : (2:K) ≠ 0) h.jn)
    (by decide) (by decide) (by decide) (q := 17) rfl
  exact ⟨hg,PureSevens.normalize hq h.jn hr ht hd⟩

theorem read (h : Pair P Q R f J) (ht : Moments P Q T)
    (hmass : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 7)
    (hi : i ≤ 4) (w : K → K)
    (hw : ∀ z ∈ group f 7, ∀ r,
      Value (center z P) (center z (y K^j*Q)) 14 128 i r → r = w z) :
    (forward T 48 j).coeff i = ∑ z ∈ group f 7, w z := by
  rw [forward,slice_coeff]
  have hs : AtIndex P (y K^j*Q) (2*24) 128 i (entry (T j) i (48-1)) :=
    ⟨_,_,(ht j).forward _,rfl⟩
  obtain ⟨u,hu,hv⟩ := hs.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← hu]
  symm
  refine (Finset.sum_congr rfl (g := u) ?_).trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  · intro z hz
    have ho := (mem_group (by decide : 0 < 7)).mp hz
    have hs := hv z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rw [ho] at hs
    exact (hw z hz _ hs).symm
  intro z hz hn
  have ho := (GD.root_mem h.monic.ne_zero).mp hz
  have hs := hv z ((rootMultiplicity_pos h.monic.ne_zero).mp ho)
  rw [mem_group (by decide : 0 < 7)] at hn
  have := hmass z
  rw [map_mul] at hs
  exact MomentOrder.light (h.source.centered z).single (l := 2)
    (by omega) (by decide) (by omega) (by omega) (by omega) hs


theorem moments (h : Pair P Q R f J) (ht : Moments P Q T)
    (ho : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 7) :
    (∀ j, X^4 ∣ forward T 48 j) ∧ ∃ v : K → K, (∀ z ∈ group f 7, v z ≠ 0) ∧
      ∀ j, (forward T 48 j).coeff 4 = ∑ z ∈ group f 7, z^j*v z := by
  constructor
  · intro j
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [read h ht ho (by omega) (fun _ => 0),Finset.sum_const_zero]
    intro z hz u hu
    have he := (mem_group (by decide : 0 < 7)).mp hz
    exact weight_early (h.chart he (by decide)) (a := 1) (b := 2)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hu
  have hs : AtIndex P Q (2*24) 128 4 (entry R 4 (48-1)) := ⟨_,_,h.table.forward _,rfl⟩
  obtain ⟨v,_,hw⟩ := hs.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hh (z : K) (hz : z ∈ group f 7) :
      Value (center z P) (center z Q) 14 128 4 (v z) := by
    have he := (mem_group (by decide : 0 < 7)).mp hz
    have hs := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rw [he] at hs
    exact hs
  refine ⟨v,?_,fun j => read h ht ho le_rfl (fun z => z^j*v z) ?_⟩
  · intro z hz hv
    obtain ⟨_,σ,hσ,_,eq⟩ := angular h ((mem_group (by decide : 0 < 7)).mp hz) (hh z hz)
    have hn : value σ 257 ≠ 0 := hσ.fourth
    simp [hv,h.jn,hn] at eq
  intro z hz u hu
  have he := (mem_group (by decide : 0 < 7)).mp hz
  have hl := (h.chart he (by decide)).weight_value (a := 1) (b := 2)
    (by decide +kernel) (by decide) rfl rfl (by decide) (hh z hz) hu
  simpa only [map_pow,border_y,eval_pow,eval_X] using hl

end J2.Seven348.Common
