module

public import J2.Twelve400.Lights

/-! # Using the opposite degree bound one coefficient at a time -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open scoped Classical
open Minors

variable {A₀ : ℕ → Plane K}

def Delay (P Q : Plane K) (k : ℕ) : Prop :=
  ∀ {i j : ℕ} {v : K}, i < 30 → j ≤ 7 → 2*i < 46+3*j →
    Value P (y K^j*Q) (3*k) 1024 i v → v = 0

theorem Axis.early (h : Axis P Q R f J k) (hi : i < 25)
    (hq : ∀ n < i, QuietAt P Q f n) : QuietAt P Q f i := by
  intro z hz hn j
  obtain ⟨_,_,hw⟩ := h.local_read (by omega : i < 30) hq hz hn
  obtain ⟨B,T,ht,hB,_⟩ := hw (y K^j)
  refine ⟨_,_,ht,hB,?_⟩
  by_contra he
  have hh := (root_mem h.data.monic.ne_zero).mp hz
  have hl := h.light z hn
  have ha := ht.power_weight (by omega) hB (by omega : i+2*(3*20) < 1024)
    he ((h.data.source.centered z).multiple (y K^j)) (by omega)
  have hb := mul_le_mul_of_nonneg_right
    (show (↑(3*20:ℕ):ℤ)+i-↑(4*20:ℕ) ≤ 4 by omega) (Int.natCast_nonneg (3*f.rootMultiplicity z))
  omega

theorem Axis.read (h : Axis P Q R f J k)
    (ht : ∀ j, Residue.Table P (y K^j*Q) (A₀ j) 60 (j+80) 6)
    (hi : i < 30) (hq : ∀ n ≤ i, QuietAt P Q f n) (j : ℕ) :
    Value P (y K^j*Q) (3*k) 1024 i ((forward A₀ 60 j).coeff i) := by
  have hg := h.data
  have ho (a : K) : (border P).rootMultiplicity a = 3*f.rootMultiplicity a := by
    rw [hg.first,order_pow hg.monic.ne_zero]
  have ha := h.high
  have hb := h.low
  have hv := ((ht j).forward 1024).select_custom (z := 0) (k := 3*k) (i := i)
    (by rw [ho,h.root]) (by omega) (by omega) (by omega)
  rw [forward,slice_coeff]
  suffices he : ∀ a : K, a ≠ 0 → 0 < (border P).rootMultiplicity a →
      ∀ w, Value (center a P) (center a (y K^j*Q)) ((border P).rootMultiplicity a) 1024 i w →
        w = 0 by
    simpa only [center,map_zero,add_zero,subst_id] using hv he
  intro a hn hp w hw
  rw [ho] at hp hw
  have hz := (root_mem hg.monic.ne_zero).mpr (show 0 < f.rootMultiplicity a by omega)
  obtain ⟨v,_,hh⟩ := h.local_read hi (fun _ h' => hq _ h'.le) hz hn
  have hv' := hq i le_rfl a hz hn 0
  have he := hh 1
  simp only [map_one,eval_one,one_mul,pow_zero] at he hv'
  obtain rfl := he.unique hv' (by omega)
  rw [map_mul] at hw
  exact (hw.unique (hh _) (by omega)).trans (mul_zero _)

theorem Axis.zero (h : Axis P Q R f J k)
    (ht : ∀ j, Residue.Table P (y K^j*Q) (A₀ j) 60 (j+80) 6)
    (hs : Delay P Q k) (hq : ∀ n < i, QuietAt P Q f n)
    (hj : j ≤ 7) (hi : 21+j < i) : forward A₀ 60 j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    apply zero_moment h.data ht (fun s hl => ih s hl (by omega) (by omega))
    intro n hn
    exact hs (by omega) hj (by omega) (h.read ht (by omega) (fun _ hl => hq _ (by omega)) j)

theorem Axis.quiet (h : Axis P Q R f J k)
    (ht : ∀ j, Residue.Table P (y K^j*Q) (A₀ j) 60 (j+80) 6)
    (hs : Delay P Q k) (hi : i < 30) : QuietAt P Q f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hq (n) (hn : n < i) := ih n hn (by omega)
    rcases lt_or_ge i 25 with he|he
    · exact h.early he hq
    let D := f.roots.toFinset
    have hw (z : K) : ∃ v : K, z ∈ D → z ≠ 0 →
        (v ≠ 0 → 3 ≤ f.rootMultiplicity z) ∧
        ∀ G : Plane K, Value (center z P) (G*center z Q)
          (3*f.rootMultiplicity z) 1024 i ((border G).eval 0*v) := by
      by_cases hz : z ∈ D ∧ z ≠ 0
      · obtain ⟨v,hv⟩ := h.local_read hi hq hz.1 hz.2
        exact ⟨v,fun _ _ => hv⟩
      exact ⟨0,fun hu hn => (hz ⟨hu,hn⟩).elim⟩
    choose w hw using hw
    have ha := h.high
    have hg := h.data
    have h₀ : (0:K) ∈ D := (root_mem hg.monic.ne_zero).mpr (by rw [h.root];omega)
    let b := i-23
    have hu (n : ℕ) (hn : n < 2) :
        (∑ z ∈ f.roots.toFinset.erase 0, z^(b+n)*w z) = 0 := by
      let j := b+n
      have hj : j ≤ 7 := by unfold j b; omega
      have hm := h.zero ht hs hq hj (by unfold j b;omega)
      have hv : AtIndex P (y K^j*Q) 60 1024 i 0 := by
        have hl := congrArg (fun g : K[X] => g.coeff i) hm
        simp only [forward,slice_coeff,coeff_zero] at hl
        exact ⟨_,_,(ht j).forward 1024,hl⟩
      obtain ⟨u,hu,hu'⟩ := hv.root_sum (r := 3) (m := 20) (c := 1)
        (by rw [map_one,one_mul,hg.first]) one_ne_zero hg.monic hg.degree
        (by decide) (by decide) (by omega)
      have ht' (z : K) (hz : z ∈ D) := hu' z ((mem_roots hg.monic.ne_zero).mp
        (Multiset.mem_toFinset.mp hz))
      have hv' := ht' 0 h₀
      rw [h.root] at hv'
      simp only [center,map_zero,add_zero,subst_id] at hv'
      have he' : u 0 = 0 := hs hi hj (by unfold j b;omega) hv'
      rw [← Finset.sum_erase_add _ _ h₀,he',add_zero] at hu
      refine Eq.trans ?_ hu
      refine Finset.sum_congr rfl ?_
      intro z hz
      obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
      have ht'' := ht' z hz
      rw [map_mul] at ht''
      have hw' := (hw z hz hn).2 (center z (y K^j))
      rw [border_center,map_pow border,border_y,eval_comp,eval_add,eval_X,zero_add,eval_C,eval_pow,eval_X] at hw'
      exact hw'.unique ht'' (by omega)
    intro z hz hn j
    have he' := h.separate w (fun z hz hn => (hw z hz hn).1) hu hz hn
    simpa only [he',mul_zero] using (hw z hz hn).2 (y K^j)

theorem Axis.vanish (h : Axis P Q R f J k) (hs : Delay P Q k) (hi : i < 30) (hj : j ≤ 7) :
    Value P (y K^j*Q) (3*k) 1024 i 0 := by
  choose A₀ ht using MomentOrder.moment_table h.data.table (by decide) (by decide)
  have hq := fun n (hn : n < 30) => h.quiet ht hs hn
  have hw := h.read ht hi (fun _ hn => hq _ (by omega)) j
  rwa [h.zero ht hs hq hj (by omega),coeff_zero] at hw

end J2.Twelve400
