module

public import J2.TwoFiftyTwo.LevelTwo.Positions
public import J2.ThreeCycle.Collect
public import J2.TwoFiftyTwo.LevelTwo.Optional

/-! # Reading the three orbit sums relative to the residue at zero -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial ThreeCycle Residue

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {f L : Polynomial K}
    {u a b c α A B : K} {xs ys zs : List K}

variable {r N i E F : ℕ}

structure Decade (r N i E F : ℕ) (P Q : Plane K) (f : K[X]) (A B : K) : Prop where
  monic : f.Monic
  degree : f.natDegree = 10
  border_p : ∃ α : K, α ≠ 0 ∧ border P = C α*f^r
  first : Cover.Character 1 3 E P
  second : Cover.Character 1 3 F Q
  pos : 0 < r
  prec : i < N
  match_phase : E+i ≡ F+1 [MOD 3]
  bn : B ≠ 0
  law : ∀ z, f.rootMultiplicity z = 1 → ∀ v,
    Value (center z P) (center z Q) r N i v → (v = 0 ∧ z ≠ 0) ∨ A*v^2*(eval z (derivative f))^3 = B

theorem cycle_sum (h : Decade r N i E F P Q f A B) (ho : Orbits f (cubic a) 3 1)
    (ha : a ≠ 0) (hu : (cubic a).IsRoot u) (e : Cycle u xs)
    (v : K → K) (hv : ∀ z ∈ xs, Value (center z P) (center z Q) r N i (v z))
    (hr : ∀ z ∈ xs, f.rootMultiplicity z = 1)
    (h₀ : A*(v 0)^2*(eval 0 (derivative f))^3 = B) :
    (xs.map v).sum/v 0 = 0 ∨ ((xs.map v).sum/v 0)^2*slope (u/a)^3 = 9 := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by rw [e.length]; decide)
  rw [e.total_at h.first h.second (b := 1) (by decide) h.match_phase h.pos h.prec v hv hz]
  rcases h.law z (hr _ hz) _ (hv _ hz) with ⟨hh,_⟩|hh
  · exact .inl (by rw [hh,mul_zero,zero_div])
  right
  rw [derivative_ratio ho ha hu (e.roots z hz)] at hh
  rw [div_pow,div_mul_eq_mul_div,
    div_eq_iff (by intro he; exact h.bn (by rw [← h₀,he]; ring))]
  have hn : A*(eval 0 (derivative f))^3 ≠ 0 := by
    intro he
    exact h.bn (by rw [← h₀,mul_right_comm,he,zero_mul])
  apply mul_left_cancel₀ hn
  linear_combination 9*(hh-h₀)

omit [CharZero K] in
private theorem cycle_ne (e : Cycle u xs) : (0:K) ∉ xs := by
  intro h
  exact e.ne (by rw [← e.roots _ h]; norm_num)

omit [CharZero K] in
private theorem together (h₁ : Cycle a xs) (h₂ : Cycle b ys) (h₃ : Cycle c zs)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (0::(xs++ys++zs)).Nodup := by
  rw [List.nodup_cons]
  refine ⟨by simp [cycle_ne h₁,cycle_ne h₂,cycle_ne h₃],
    List.nodup_append.mpr ⟨h₁.disjoint h₂ hab,h₃.nodup,?_⟩⟩
  rintro z hz _ hw rfl
  rcases List.mem_append.mp hz with hx|hx
  · exact hac ((h₁.roots _ hx).symm.trans (h₃.roots _ hw))
  exact hbc ((h₂.roots _ hx).symm.trans (h₃.roots _ hw))

omit [CharZero K] in
theorem representatives (hl : Opposite.masses L = [1,1,1]) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      L.rootMultiplicity u = 1 ∧ L.rootMultiplicity v = 1 ∧ L.rootMultiplicity w = 1 := by
  classical
  have hm := List.perm_insertionSort (· ≥ ·)
    (L.roots.toFinset.toList.map (fun z => L.rootMultiplicity z))
  change (Opposite.masses L).Perm _ at hm
  rw [hl] at hm
  have he := hm.length_eq
  rw [List.length_map] at he
  have ht := Finset.nodup_toList L.roots.toFinset
  generalize L.roots.toFinset.toList = l at he hm ht
  obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp he.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at ht
  have hy (t : K) (h : t ∈ [u,v,w]) : L.rootMultiplicity t = 1 := by
    have hv := hm.mem_iff.mpr (List.mem_map.mpr ⟨t,h,rfl⟩)
    simpa using hv
  exact ⟨u,v,w,ht.1.1,ht.1.2,ht.2.1,hy u (by simp),hy v (by simp),hy w (by simp)⟩

theorem Decade.impossible [IsAlgClosed K] (h : Decade r N i E F P Q f A B) (ho : Orbits f (cubic a) 3 1)
    (ha : a ≠ 0) (hl : Opposite.masses (cubic a) = [1,1,1]) (hv : AtIndex P Q (r*10) N i 0) :
    False := by
  obtain ⟨u,t,w,hut,huw,htw,hu,ht,hw⟩ := representatives hl
  have hr {z : K} (he : (cubic a).rootMultiplicity z = 1) : (cubic a).IsRoot z :=
    (rootMultiplicity_pos ho.ne).mp (by omega)
  have hn {z : K} (he : (cubic a).rootMultiplicity z = 1) : z ≠ 0 := by
    intro hz
    exact ho.nz (hz ▸ hr he : (cubic a).IsRoot 0)
  obtain ⟨l,hl⟩ := cycle (hn hu)
  obtain ⟨m,hm⟩ := cycle (hn ht)
  obtain ⟨n,hn⟩ := cycle (hn hw)
  have ho' {r : K} {s : List K} (hc : Cycle r s) (he : (cubic a).rootMultiplicity r = 1)
      (z : K) (hz : z ∈ s) : f.rootMultiplicity z = 1 := by
    have hz' : z ≠ 0 := by rintro rfl; exact cycle_ne hc hz
    rw [ho.order hz',hc.roots _ hz,he]
  have hd (z : K) (hz : z ∈ 0::(l++m++n)) : f.rootMultiplicity z = 1 := by
    simp only [List.mem_cons,List.mem_append] at hz
    rcases hz with rfl|((hz|hz)|hz)
    · exact ho.order_zero
    · exact ho' hl hu _ hz
    · exact ho' hm ht _ hz
    exact ho' hn hw _ hz
  obtain ⟨α,hα,hp⟩ := h.border_p
  obtain ⟨v,he,hv'⟩ := hv.all_roots (r := r) (m := 10) hp hα h.monic h.degree
    h.pos (by decide) h.prec (together hl hm hn hut huw htw)
    (by intro z hz; rw [hd _ hz]; decide) (by
      rw [List.map_congr_left hd,List.map_const',List.length_cons,List.length_append,
        List.length_append,hl.length,hm.length,hn.length]
      decide)
  have hh (z : K) (hz : z ∈ 0::(l++m++n)) :
      Value (center z P) (center z Q) r N i (v z) := by
    simpa only [hd z hz,mul_one] using hv' _ hz
  have h₀ := (h.law 0 ho.order_zero _ (hh 0 (by simp))).resolve_left (fun e => e.2 rfl)
  have hv₀ : v 0 ≠ 0 := fun e => h.bn (by rw [← h₀,e]; ring)
  have hx := cycle_sum h ho ha (hr hu) hl v (fun z hz => hh z (by simp [hz])) (ho' hl hu) h₀
  have hy := cycle_sum h ho ha (hr ht) hm v (fun z hz => hh z (by simp [hz])) (ho' hm ht) h₀
  have hz := cycle_sum h ho ha (hr hw) hn v (fun z hz => hh z (by simp [hz])) (ho' hn hw) h₀
  have sep {x y : K} (hxy : x ≠ y) : x/a ≠ y/a := by
    intro e
    exact hxy (by rw [← div_mul_cancel₀ x ha,e,div_mul_cancel₀ _ ha])
  apply optional (cubic_root ha (hr hu)) (cubic_root ha (hr ht)) (cubic_root ha (hr hw))
    (sep hut) (sep huw) (sep htw) hx hy hz
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append] at he
  field_simp
  linear_combination he

end J2.TwoFiftyTwo.LevelTwo
