module

public import J2.FourHundred.FifteenThreeInput
public import J2.FourHundred.FifteenThreeIntegral
public import J2.Light.Pair
import J2.Residue.RootSum
import J2.Residue.Prepare
import J2.Approx.Row

/-! # The two roots of the switched table and the arc at the origin -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

structure Pair (P Q : Plane K) (f : K[X]) (z J : K) : Prop extends
    Face 3 5 20 3 20 P Q f J where
  nz : z ≠ 0
  light : f.rootMultiplicity 0 = 5
  heavy : f.rootMultiplicity z = 15
  sites : f.roots.toFinset = {0,z}

theorem setup (g : Routed P Q H z 3 5 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩) :
    ∃ U V : Plane K, ∃ f t J B M, (∃ R S, Setup R S U V f J) ∧
      Pair U V f t J ∧ Minors.Table V (U^2) B 100 512 5 M ∧
      RationalMinors.Cap 100 300 4 20 512 5 M := by
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have ht := g.toBranch.column_positions ho
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 60 20 4 1 20 3 15).corners 3 5 = [(0,[15])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hc
  obtain ⟨R,S,U,V,J,h⟩ := input g
  obtain ⟨B,M,hm,hb⟩ := h.table
  have hd := ho.orbits.total
  rw [GD.unit_degree g.row_ne,g.row_degree,hc.1] at hd
  rw [show 20-1*L.natDegree = 5 by omega] at ht
  obtain ⟨s,hs,h₁⟩ := (Opposite.masses_mem L).mp
    (show 15 ∈ Opposite.masses L by simp [hc.2])
  obtain ⟨t,_,he⟩ := ht.realize s
    (fun u => by subst s; exact ht.nz ((mem_roots ht.ne).mp (Multiset.mem_toFinset.mp hs)))
  have h₂ := he.trans h₁
  have hn : t ≠ 0 := by
    intro e
    rw [e,ht.order_zero] at h₂
    contradiction
  refine ⟨U,V,_,t,J,B,M,⟨_,_,h⟩,⟨h.toFace,hn,ht.order_zero,h₂,?_⟩,hm,hb⟩
  let f := GD.unitLeading (col H)
  have heq : f.roots.toFinset.card = 2 := by
    let φ : ℕ → ℕ := fun n => if 0 < n then 1 else 0
    have hw := ht.sum φ (by decide)
    rw [ht.order_zero,← Opposite.masses_sum L φ,hc.2] at hw
    calc
      _ = ∑ _ ∈ f.roots.toFinset, 1 := by simp
      _ = ∑ t ∈ f.roots.toFinset, φ (f.rootMultiplicity t) := by
        exact Finset.sum_congr rfl fun t i => (ite_eq_left ((GD.root_mem ht.full_ne).mp i)).symm
      _ = _ := by simpa [φ] using hw
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    rw [GD.root_mem h.monic.ne_zero]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · rw [ht.order_zero]; decide
    · rw [h₂]; decide
  · rw [heq,Finset.card_pair (Ne.symm hn)]

namespace Pair

omit [CharZero K] in
theorem split (h : Pair P Q f z J) (hi : i < 512) (hv : AtIndex Q G 100 512 i v) :
    ∃ u w, u+w = v ∧ Value (center 0 Q) (center 0 G) 25 512 i u ∧
      Value (center z Q) (center z G) 75 512 i w := by
  obtain ⟨w,he,hw⟩ := hv.root_sum (r := 5) (c := 1) (by simpa using h.second) one_ne_zero
    h.monic h.degree (by decide) (by decide) hi
  rw [h.sites,Finset.sum_pair (Ne.symm h.nz)] at he
  have h₀ := hw 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.light]; decide))
  have hz := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.heavy]; decide))
  rw [h.light] at h₀
  rw [h.heavy] at hz
  exact ⟨_,_,he,h₀,hz⟩

omit [CharZero K] in
theorem values (h : Pair P Q f z J) (G : Plane K) (hi : i < 512) :
    ∃ u w, Value (center 0 Q) (center 0 G) 25 512 i u ∧
      Value (center z Q) (center z G) 75 512 i w := by
  obtain ⟨B,R,hr,_⟩ := prepared (P := Q) (m := 100) (N := 512)
    (by rw [h.second]; exact h.monic.pow _) (by rw [h.second,natDegree_pow,h.degree])
    (by decide) (by decide) G
  obtain ⟨u,w,_,hu,hw⟩ := h.split hi ⟨B,R,hr,rfl⟩
  exact ⟨_,_,hu,hw⟩

set_option maxRecDepth 5000 in
theorem arc (h : Pair P Q f z J) :
    ∃ β : K[X], β.eval 0 = 0 ∧ Light.Deep 4 60 (translateY β P) ∧
      Light.Deep 4 100 (translateY β Q) := by
  have hs : Starts (center 0 Q) 25 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    (by rw [h.second,order_pow h.monic.ne_zero,h.light])
  have he : localJac 100 60 Q P = x K^157 * MvPolynomial.C (-J) := by
    have hh := h.equation
    norm_num at hh
    rw [localJac_swap,hh,map_neg,mul_neg,mul_comm]
  obtain ⟨β,hβ,hq,hp⟩ := Light.unit_arc (E := 100) (F := 60) (a := 4) (c := 3)
    hs (by decide) rfl (by decide) he (by simpa using h.jn) (by decide +kernel)
  exact ⟨_,hβ,hp,hq⟩

end Pair

end J2.FourHundred.FifteenThree
