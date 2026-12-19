module

public import J2.ThreeEightyFour.FiveTwelve
public import J2.TripleSixteen.Moments
import J2.Poles.NestedSplit
import J2.Twenty375.Pull
import J2.Residue.LevelZero
import J2.Residue.ReadZoom
import J2.Cover.Masses

/-! # The integral split at index 56 and its two empty residue rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical

structure Column (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Face 2 3 4 6 12 P Q f J where
  orders : TripleSixteen.SimpleOrTriple f
  count : 2 ≤ (group f 3).card ∧ (group f 3).card ≤ 4
  vanish : ∀ (A : K[X]) (i : ℕ), 4 < i → i + A.natDegree ≤ 10 →
    AtIndex P (vertical A*Q) 24 128 i 0

/-- The two light roots have no contribution before row 24. -/
theorem early (h : Face 2 3 16 7 16 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hp : Level (dir 1 1) P 32) (hq : Level (dir 1 1) Q 48)
    (hg : Level (dir 1 1) G n) (hi : 17+n < i) (hi' : i < 24) :
    Value (center z P) (center z (G*Q)) 24 512 i 0 := by
  have hb : (border P).natDegree = 32 := by rw [h.first,natDegree_pow,h.degree]
  have ht : AtIndex P (G*Q) 32 512 i 0 :=
    above_level (γ := 1) (n := n+48) hp (hg.mul hq) (by rw [h.first];exact pow_ne_zero _ h.monic.ne_zero)
      hb (by decide) (by decide) (by omega)
  obtain ⟨g,hs,hw⟩ := ht.root_sum (c := 1) (r := 2) (m := 16)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  have hz' : z ≠ 0 := by rintro rfl;omega
  have hz₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  have h₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity 0 by omega)
  have h₂ := Finset.mem_erase.mpr ⟨hz'.symm,h₁⟩
  have hu := Finset.add_sum_erase _ f.rootMultiplicity hz₁
  have hv := Finset.add_sum_erase _ f.rootMultiplicity h₂
  rw [GD.degree_sum,h.degree,hz] at hu
  rw [Finset.sum_eq_single_of_mem z hz₁] at hs
  · have ht := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rwa [hs,hz] at ht
  intro t ht htz
  have hm : f.rootMultiplicity t ≤ 2 := by
    by_cases he : t = 0
    · rw [he,h₀]
    have hh := Finset.single_le_sum (f := f.rootMultiplicity) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨he,Finset.mem_erase.mpr ⟨htz,ht⟩⟩)
    omega
  have hm' := (GD.root_mem h.monic.ne_zero).mp ht
  obtain ⟨_,_,p,he,hr⟩ := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hm')
  by_contra hn
  have ht' := p.power_weight (by omega) he (by omega) (hr.trans_ne hn)
    ((h.source.multiple G).centered t) (by omega)
  interval_cases f.rootMultiplicity t <;> omega

theorem pull (h : Face 2 3 16 7 16 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hp : Level (dir 1 1) P 32) (hq : Level (dir 1 1) Q 48)
    (t : Tie (center z P) (center z Q) 2 3 12 1 1)
    (ha : a ≠ 0) (b : K) (A : K[X]) (i : ℕ) (hi : 4 < i) (hi' : i+A.natDegree ≤ 10) :
    AtIndex (MvPolynomial.C a*focus 1 1 24 (center z P))
      (vertical A*(MvPolynomial.C b*focus 1 1 36 (center z Q))) 24 128 i 0 := by
  let G := Twenty375.pull z A.natDegree (vertical A)
  have hg : Level (dir 1 1) G A.natDegree := by
    simpa [Level] using Twenty375.pull_bound (Twenty375.vbound A).2
      (i := 0) (Twenty375.vbound A).1 z
  have he : zoom 1 1 (center z G) = x K^A.natDegree*vertical A :=
    Twenty375.pull_chart (Twenty375.vbound A).2 z
  have hw := early h hz h₀ hp hq hg (i := i+13+A.natDegree) (by omega) (by omega)
  have hh := hw.zoom_to (n := A.natDegree+36) (j := i) (M := 128)
    (W := vertical A*focus 1 1 36 (center z Q)) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) t.first (by rw [map_mul,map_mul,he,zoom_eq t.second,pow_add,focus];ring_nf)
    (by omega) (by omega)
  rw [mul_left_comm (vertical A)]
  exact hh.scale_zero ha b

def regular (p : Choice) : Bool :=
  let n := (if p.zero = 3 then 1 else 0) +
    (p.orders.map (fun l => if 1 < l then 1 else 0)).sum
  decide (p.a = 1 ∧ p.b = 1 ∧ p.d = 4 ∧ p.e = 6 ∧
    2 ≤ n ∧ n ≤ 4) && (p.zero::p.orders).all (fun l => decide (l ≤ 1 ∨ l = 3))

omit [IsAlgClosed K] in
theorem classify (ho : Orbits f L 1 (f.rootMultiplicity 0))
    (hh : regular ⟨1,1,4,6,f.rootMultiplicity 0,Opposite.masses L⟩ = true) :
    TripleSixteen.SimpleOrTriple f ∧ 2 ≤ (group f 3).card ∧ (group f 3).card ≤ 4 := by
  obtain ⟨xs,hn,hx,hu,hv⟩ := Cover.large ho 1
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_cons,List.all_eq_true,
    ← hx] at hh
  obtain ⟨⟨_,_,_,_,h₁,h₂⟩,hz,hm⟩ := hh
  have he (t : K) (ht : t ∈ xs) : f.rootMultiplicity t = 3 := by
    obtain ⟨hs,hl⟩ := hu t ht
    exact (hm _ hs).resolve_left hl.not_ge
  have hs : group f 3 = if f.rootMultiplicity 0 = 3 then insert 0 xs.toFinset else xs.toFinset := by
    ext t
    rw [mem_group (by decide)]
    by_cases ht : t = 0
    · subst t
      split <;> simp_all only [Finset.mem_insert, List.mem_toFinset, (List.nodup_cons.mp hn).1,
        or_false,iff_self]
    by_cases ht' : t ∈ xs
    · split <;> simp [he t ht',ht']
    have ht'' := hv t ht ht'
    have hc : f.rootMultiplicity t ≠ 3 := by omega
    split <;> simp [ht,ht',hc]
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases ht₀ : t = 0
    · subst t;omega
    exact hv t ht₀ (fun h => ht (he t h))
  rw [List.nodup_cons] at hn
  rw [hs]
  split <;> rename_i h <;> simp [h,hn.1,List.toFinset_card_of_nodup hn.2] at h₁ h₂ ⊢ <;> omega

/-- Retain the two parent polynomials for later degree estimates at the light roots. -/
structure Attached (U V : Plane K) : Prop where
  parent : ∃ P Q : Plane K, ∃ f : K[X], ∃ J z a b : K,
    Exterior 2 3 16 7 16 56 1 P Q f J ∧ Level (dir 1 1) P 32 ∧ Level (dir 1 1) Q 48 ∧
    f.rootMultiplicity z = 12 ∧ f.rootMultiplicity 0 = 2 ∧
    Tie (center z P) (center z Q) 2 3 12 1 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧
    U = MvPolynomial.C a*focus 1 1 24 (center z P) ∧
    V = MvPolynomial.C b*focus 1 1 36 (center z Q)

theorem integral (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hp : Level (dir 1 1) P 32) (hq : Level (dir 1 1) Q 48)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2) :
    ∃ U V : Plane K, ∃ F : K[X], ∃ d : K, Column U V F d ∧ Attached U V := by
  obtain ⟨U,V,H,a,b,d,e,L,path,c,t,u,sp,ho,hm⟩ := h.index.choices hz
    (h.toFace.chart hz (by decide)) (Sixteenths.parent h.toFace h₀ z) (by decide +kernel)
  have hr := List.all_eq_true.mp
    (show ((live 2 3 16 7 2 0 1 12).filter (compatible 2 3 16 56)).all regular = true
      by decide +kernel) _ hm
  have hr' := hr
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at hr'
  obtain ⟨⟨rfl,rfl,rfl,rfl,_⟩,_⟩ := hr'
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨α,β,J',hα,hβ,hh⟩ := normalized_child c t u sp
  rw [← GD.unit_order (sp.col_ne t.bp) 0] at ho hr
  obtain ⟨hs,hc⟩ := classify ho hr
  exact ⟨_,_,_,_,⟨hh,hs,hc,pull h.toFace hz h₀ hp hq t hα β⟩,
    ⟨P,Q,f,J,z,α,β,h,hp,hq,hz,h₀,t,hα,hβ,rfl,rfl⟩⟩

end J2.ThreeEightyFour.Twelve
