module

public import J2.Orbit360.Weights
public import J2.Orbit360.Square
public import J2.Approx.Window

/-! # The two ternary resolutions of each triple point -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]
open ThreeCycle Opposite

omit [CharZero K] [IsAlgClosed K] in
theorem one_cycle (h : AtIndex P Q 18 100 i v) (hv : i < 100)
    (hn : a ≠ 0) (hp : border P = C a*f^6) (hm : f.Monic) (hd : f.natDegree = 3)
    {u : K} {xs : List K} (ha : Cycle u xs) (hz : ∀ z ∈ xs, f.rootMultiplicity z = 1)
    (cp : Cover.Character j 3 0 P) (cq : Cover.Character j 3 0 Q)
    (hj : j*j ≡ 1 [MOD 3]) (hi : i ≡ j [MOD 3]) :
    ∃ z w, f.rootMultiplicity z = 1 ∧
      Value (center z P) (center z Q) 6 100 i w ∧ 3*w = v := by
  obtain ⟨w,hw,hh⟩ := h.all_roots (r := 6) (m := 3) hp hn hm hd (by decide)
    (by decide) hv ha.nodup (by intro z h; rw [hz _ h]; decide)
    (by rw [List.map_congr_left hz,List.map_const',ha.length]; decide)
  obtain ⟨z,hz'⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by rw [ha.length]; decide)
  have h₁ (t : K) (ht : t ∈ xs) : Value (center t P) (center t Q) 6 100 i (w t) := by
    simpa only [hz _ ht] using hh t ht
  rw [ha.total_at cp cq hj (by simpa) (by decide) hv w h₁ hz'] at hw
  exact ⟨z,_,hz _ hz',h₁ _ hz',hw⟩

theorem simple_cycle {u : ℕ} {L : K[X]}
    (s : Split P Q H 3 4 3 u 3) (g : Tie P Q 3 4 3 u 3)
    (ho : Orbits (GD.unitLeading (col H)) L 3 0) (hl : masses L = [1])
    (h : AtIndex ((focus u 3 (3*3) P)^2) V 18 100 i v) (hi : i < 100)
    (hq : Cover.Character j 3 0 V) (hj : j*j ≡ 1 [MOD 3]) (hu : 3 ∣ u+j)
    (he : i ≡ j [MOD 3]) :
    ∃ z w, (col H).rootMultiplicity z = 1 ∧
      Value (center z ((focus u 3 (3*3) P)^2)) (center z V) 6 100 i w ∧ 3*w = v := by
  classical
  obtain ⟨a,ha,hr⟩ := (masses_mem L).mp (show 1 ∈ masses L by simp [hl])
  have hn : a ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp ha))
  obtain ⟨xs,hx⟩ := cycle hn
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized g
  have hz (z : K) (ht : z ∈ xs) : (GD.unitLeading (col H)).rootMultiplicity z = 1 := by
    have hh : z ≠ 0 := fun e => hn ((hx.roots _ ht).symm.trans (by simp [e]))
    rw [ho.order hh,hx.roots _ ht,hr]
  have hp' : border ((focus u 3 (3*3) P)^2) =
      C (α^2)*(GD.unitLeading (col H))^6 := by
    rw [map_pow,hp,mul_pow,← map_pow,← pow_mul]
  obtain ⟨z,w,hh,hw⟩ := one_cycle h hi (pow_ne_zero _ hα) hp' hm hd hx hz
    ((g.first.focus_character g.bp hu (by decide)).pow 2) hq hj he
  rw [GD.unit_order (s.col_ne g.bp)] at hh
  exact ⟨z,w,hh,hw⟩

theorem stage {u x : ℕ} {L : K[X]}
    (h : Chart U V 3 4 12 6 3) (t : Tie U V 3 4 3 u 3)
    (c : Cut 3 4 12 6 3 u 3 D k) (s : Split U V H 3 4 3 u 3)
    (ho : Orbits (GD.unitLeading (col H)) L 3 0) (hl : masses L = [1])
    (hk : D < k*1) (hx : x*x ≡ 1 [MOD 3]) (hu : 3 ∣ u+x)
    (he : j ≡ x [MOD 3]) (hi : j+(u*(0+2*(4*3))) = 3*i+u*(2*(3*3)-1))
    (hn : u*(2*(3*3))+(u*(0+2*(4*3))+100) ≤ 3*512) (hj : j < 100)
    (path : Shifts 3 4 6 3 P Q U V) (hv : Value (P^2) (G*Q^2) 18 512 i v) :
    ∃ (A B W : Plane K) (w : K), Chart A B 3 4 D k 1 ∧
      Value (A^2) (W*B^2) 6 100 j w ∧
      3*w = v ∧ (border W).eval 0 = (border G).eval 0 := by
  obtain ⟨R,hr,hR⟩ := carry_power hv (by decide) path
  have hr' : Bound (inward u 3) R (-((u:ℤ)*↑(0:ℕ))) := by simpa using nonpos R u 3
  obtain ⟨ht,hc⟩ := hr.next_weight (M := 100) (u := x) (F := 0)
    (by decide) t.ap t.bp (t.first.inward_power 2) t.second hr' hi hn
  have hd : 3 ∣ u*(0+2*(4*3))+0 := by
    rw [add_zero,zero_add]
    exact dvd_mul_of_dvd_right (by decide) _
  change AtIndex (focus u 3 (2*(3*3)) (U^2)) _ _ _ _ _ at ht
  rw [t.first.focus_power] at ht
  obtain ⟨z,w,hz,hw,hv⟩ := simple_cycle s t ho hl ht hj (hc hu hd) hx hu he
  rw [map_mul,map_pow,map_pow] at hw
  refine ⟨_,_,_,w,?_,hw,hv,?_⟩
  · exact h.child t c s z hz hk
  have he' : border (focus u 3 0 R) = C ((border R).eval 0) := by
    simpa only [initialCol,focus,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) R t.ap t.bp)
  rw [border_center,he',C_comp,eval_C,hR]

end J2.Orbit360
