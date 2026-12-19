module

public import J2.FourClusters.Residues
public import J2.ThreeQuartets.Fourth
public import J2.Cover.Grid
public import J2.Opposite.Count
public import J2.Poles.GroupMoments

/-! # The cubical orbit and the nonvanishing of the second trace -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


structure Wheel (f : K[X]) (a b l : K) : Prop where
  distinct : ([0,a,b,l] : List K).Nodup
  cubeB : b^3 = a^3
  cubeL : l^3 = a^3
  orders : ∀ z ∈ [0,a,b,l], f.rootMultiplicity z = 4

theorem wheel (ho : Orbits f L 3 4) (hl : Opposite.masses L = [4]) :
    ∃ a b l, Wheel f a b l := by
  classical
  obtain ⟨x,hx,h₄⟩ := (Opposite.masses_mem L).mp (show 4 ∈ Opposite.masses L by simp [hl])
  have hn : x ≠ 0 := fun e => ho.nz (by
    rw [Multiset.mem_toFinset,mem_roots ho.ne] at hx
    rw [e] at hx
    exact hx)
  let xs := ((X^3-C x).roots.toFinset).toList
  have hd : xs.length = 3 := by rw [Finset.length_toList,fiber_card (by decide) hn]
  have ht (t : K) (he : t ∈ xs) : t^3 = x := by
    simpa only [xs,Finset.mem_toList,Multiset.mem_toFinset,
      mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 3) x),IsRoot,eval_sub,eval_pow,
      eval_X,eval_C,sub_eq_zero] using he
  have hu (t : K) (he : t ∈ xs) : t ≠ 0 := fun e => hn (by rw [← ht t he,e]; simp)
  have hs : (0::xs).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hu _ h rfl,Finset.nodup_toList _⟩
  have hh : ∀ t ∈ 0::xs, f.rootMultiplicity t = 4 := by
    intro t h
    rcases List.mem_cons.mp h with rfl|h
    · exact ho.order_zero
    rw [ho.order (hu t h),ht t h,h₄]
  obtain ⟨a,b,l,he⟩ := List.length_eq_three.mp hd
  rw [he] at hs ht hh
  exact ⟨a,b,l,hs,(ht b (by simp)).trans (ht a (by simp)).symm,
    (ht l (by simp)).trans (ht a (by simp)).symm,hh⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Wheel.ne (h : Wheel f a b l) : a ≠ 0 := by
  have hh := h.distinct
  intro he
  simp [he] at hh

omit [CharZero K] [IsAlgClosed K] in
theorem Wheel.traces_mod {r s t A d e : ℕ} (h : Wheel f a b l) (hf : f.Monic) (hd : f.natDegree = 16)
    (hp : border P = f^r) (hr : 0 < r)
    (hg : Grid P A 3 s) (hg' : Grid Q A 3 t)
    (hu : 3 ∣ A+d) (hd' : e*d ≡ 1 [MOD 3]) (he : s+i ≡ t+d [MOD 3]) (hi : i < N)
    (hv : AtIndex P Q (r*16) N i v) :
    ∃ u w, v = u+3*w ∧ Value (center 0 P) (center 0 Q) (r*4) N i u ∧
        Value (center a P) (center a Q) (r*4) N i w := by
  have ht : ∀ z ∈ [0,a,b,l], 0 < f.rootMultiplicity z := by intro z hz; rw [h.orders z hz]; decide
  have hh : ([0,a,b,l].map (fun z => f.rootMultiplicity z)).sum = 16 := by
    simp [h.orders 0 (by simp),h.orders a (by simp),h.orders b (by simp),h.orders l (by simp)]
  obtain ⟨p,hv',hw⟩ := hv.all_roots (c := 1) (r := r) (by simpa using hp) one_ne_zero
    hf hd hr (by decide) hi h.distinct ht hh
  have hm (z : K) (hz : z ∈ [0,a,b,l]) :
      Value (center z P) (center z Q) (r*4) N i (p z) := by
    simpa only [h.orders z hz] using hw z hz
  have hu (z : K) (hz : z ∈ [0,a,b,l]) (hc : z^3 = a^3) : p z = p a :=
    (Cover.agree (hg.character (E := s) (by decide) hu
      (by rw [sub_self]; exact dvd_zero _))
      (hg'.character (E := t) (by decide) hu
        (by rw [sub_self]; exact dvd_zero _))
      (by decide) hd' he (by omega) hi h.ne hc (hm a (by simp)) (hm z hz)).symm
  refine ⟨_,_,?_,hm 0 (by simp),hm a (by simp)⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    hu b (by simp) h.cubeB,hu l (by simp) h.cubeL] at hv'
  linear_combination -hv'

omit [CharZero K] [IsAlgClosed K] in
theorem Wheel.traces {r s t : ℕ} (h : Wheel f a b l) (hf : f.Monic) (hd : f.natDegree = 16)
    (hp : border P = f^r) (hr : 0 < r)
    (hg : Grid P 2 3 s) (hg' : Grid Q 2 3 t)
    (he : s+i ≡ t+1 [MOD 3]) (hi : i < 400)
    (hv : AtIndex P Q (r*16) 400 i v) :
    ∃ u w, v = u+3*w ∧ Value (center 0 P) (center 0 Q) (r*4) 400 i u ∧
        Value (center a P) (center a Q) (r*4) 400 i w :=
  h.traces_mod hf hd hp hr hg hg' (by decide : 3 ∣ 2+1) (e := 1) (by decide) he hi hv

omit [IsAlgClosed K] in
theorem conflict (hn : J ≠ 0) (h₀ : TwinLaw J (-3*v) (-3*w)) (h : TwinLaw J v w) : False := by
  have hh := ThreeQuartets.fourth h hn
  have hg := ThreeQuartets.fourth h₀ hn
  unfold ThreeQuartets.Fourth at hh hg
  have he := mul_ne_zero hn (pow_ne_zero 3 (h.ne hn))
  have ht : 24*w^2 = 5*(J*v^3) := by
    apply mul_left_cancel₀ he
    linear_combination (81*hh-hg)/3240
  exact (mul_ne_zero (by norm_num : (250:K) ≠ 0) (pow_ne_zero 2 he)) (by
    linear_combination 3*hh - (24*w^2+35*(J*v^3))*ht)

theorem nonzero (h : Input P Q f J) (r : Wheel f a b l) (hp : Grid P 2 3 48) (hq : Grid Q 2 3 64)
    (hv : AtIndex P Q 48 400 20 0) (hw : AtIndex Q (P^3) 64 400 81 0) : False := by
  obtain ⟨u,v,he,hu,hv⟩ := r.traces (r := 3) (s := 48) (t := 64) h.monic h.degree h.first
    (by decide) hp hq (by decide) (by decide) hv
  obtain ⟨p,q,he',hp',hq'⟩ := r.traces (r := 4) (s := 64) (t := 144) h.monic h.degree h.second
    (by decide) hq (hp.pow 3) (by decide) (by decide) hw
  rw [map_pow] at hp' hq'
  have ht := h.twin (r.orders 0 (by simp)) hu hp'
  have hs := h.twin (r.orders a (by simp)) hv hq'
  rw [show u = -3*v by linear_combination -he,show p = -3*q by linear_combination -he'] at ht
  exact conflict (div_ne_zero h.jn (by norm_num)) ht hs

end J2.FourClusters
