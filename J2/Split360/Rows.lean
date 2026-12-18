module

public import J2.Path.RowSite
public import J2.ThreeSixty.Table
public import J2.CommonRow.Horizontal

/-! # The paired heavy roots on the two horizontal rows -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Sieve Opposite

omit [CharZero K] [IsAlgClosed K] in
theorem companion (hf : f ≠ 0) (h₀ : f.rootMultiplicity 0 = n)
    (hn : 0 < n) (ht : ((masses f).map fun i => if i = n then 1 else 0).sum = 2) :
    ∃ b : K, b ≠ 0 ∧ f.rootMultiplicity b = n := by
  by_contra! h
  rw [masses_sum, Finset.sum_eq_single_of_mem (0:K) ((GD.root_mem hf).mpr (by omega))] at ht
  · simp [h₀] at ht
  intro b _ hb
  simp [h b hb]

theorem roots15 (h : Horizontal P Q T 3 4 75 15) (hc : Centered P Q 3 4 75 15 35) :
    ∃ b e : K, b ≠ 0 ∧ e ≠ 0 ∧ e ≠ b ∧
    (row T).rootMultiplicity b = 35 ∧ (row T).rootMultiplicity e = 5 := by
  obtain ⟨_,_,M,B,u,v,D,c,k,path,g,he,hm⟩ :=
    h.routed (t := 0) (by rw [h.order_zero hc]; decide)
      (lo := 360) (hi := 360) (by decide) (by decide)
  have hx : track 3 4 75 15 M B u v D c k path (masses (row T)) ∈ afterNine 360 360 := by
    refine List.mem_filter.mpr ⟨g.remaining_mem hm,?_⟩
    rw [Bool.not_eq_true',← Bool.not_eq_true]
    intro hn
    simp only [Track.nine,track,Nat.add_sub_cancel] at hn
    exact nine_excludes g.centered.toNormal hn
  have ha : (afterNine 360 360).all (fun w => decide
      (w.candidate.shape.r = 3 → w.candidate.shape.s = 4 → w.height = 15 → w.route.endpoint = 35 →
       w.horizontal = [35,35,5])) = true := by
    rw [to360]
    decide +kernel
  have hv : masses (row T) = [35,35,5] :=
    of_decide_eq_true (List.all_eq_true.mp ha _ hx) rfl rfl rfl (he.trans (h.order_zero hc))
  obtain ⟨b,hb,ho⟩ := companion h.ne (h.order_zero hc) (by decide) (by rw [hv];decide)
  obtain ⟨e,_,he⟩ := (masses_mem (row T)).mp (show 5 ∈ masses (row T) by rw [hv];simp)
  exact ⟨b,e,hb,by rintro rfl;rw [h.order_zero hc] at he;omega,
    by rintro rfl;omega,ho,he⟩

theorem site15 (h : Horizontal P Q T 3 4 75 15) (hc : Centered P Q 3 4 75 15 35)
    (ht : (row T).rootMultiplicity t = 35) :
    ∃ H z, Routed (translateX t P) (translateX t Q) H z 3 4 75 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩ := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,_,hg⟩ :=
    h.row_site hc (by decide) (by rw [ht];decide : 15 < (row T).rootMultiplicity t)
      (lo := 360) (hi := 360) (by decide) (by decide)
  have hs : rowSites (afterNine 360 360) 3 4 75 15 35 =
      [(⟨35,15,5,2,5,3,7⟩,⟨35,5,[]⟩)] := by rw [to360]; decide +kernel
  rw [hs,List.mem_singleton] at hg
  cases hg
  exact ⟨H,z,g⟩

end J2.Split360
