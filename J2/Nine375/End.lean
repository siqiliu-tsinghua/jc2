module

public import J2.Nine375.Lift

/-! # All four possible splittings of the ninefold point at degree 375 -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem shape (s : Split P Q H 4 5 9 13 8) (hz : (col H).rootMultiplicity 0 = 1) :
    ∃ d : K, d ≠ 0 ∧ GD.unitLeading (col H) = X*(X^8-C d) := by
  have hn := s.col_ne (by decide)
  let f := GD.unitLeading (col H)
  have hm : f.Monic := GD.unit_monic hn
  have hd : f.natDegree = 9 := (GD.unit_degree hn).trans (s.degree (by decide))
  have h₁ : f.coeff 1 ≠ 0 := by
    have hh := GD.unit_order hn 0
    rw [hz,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X] at hh
    rw [← show f.natTrailingDegree = 1 from hh]
    exact coeff_natTrailingDegree_ne_zero.mpr hm.ne_zero
  refine ⟨-f.coeff 1,neg_ne_zero.mpr h₁,?_⟩
  change f = _
  rw [map_neg,sub_neg_eq_add,mul_add,← pow_succ',mul_comm X (C _)]
  ext i
  by_cases hi : i = 1
  · simp [hi,coeff_X_pow]
  by_cases hi' : i = 9
  · subst i
    have h₉ : f.coeff 9 = 1 := hd ▸ hm.coeff_natDegree
    simp [h₉,coeff_X_pow]
  have hh : f.coeff i = 0 := by
    by_contra hu
    have hl := (Polynomial.le_natDegree_of_ne_zero hu).trans hd.le
    unfold f GD.unitLeading at hu
    rw [coeff_mul_C] at hu
    have hk := s.column_class (by decide) (left_ne_zero_of_mul hu)
    unfold Nat.ModEq at hk
    omega
  simp [coeff_X_pow,coeff_X,hh,Ne.symm hi,hi']


omit [IsAlgClosed K] in
theorem last (h : Face 4 5 3 19 9 P Q f J) (hz : f.rootMultiplicity 0 = 1)
    (hd : a ≠ 0) (hf : f = X*(X^8-C a))
    (hv : ∀ u v, AtIndex (P^5) (y K^2*Q*delta P Q u v) 180 128 8 0) : False := by
  obtain ⟨u,v,T,hT,hs⟩ := correction h hz
  obtain ⟨B,R,hw,he⟩ := hv u v
  have hh : border (P^5) = f^20 := by rw [map_pow,h.first,← pow_mul]
  have hd' : (f^20).natDegree = 180 := by rw [natDegree_pow,h.degree]
  obtain ⟨S,c,_,_,hdS,ht,hdiv⟩ := hw.lead_coeff (by decide : 8 < 128) (by rw [hh,hd'])
    (hh.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    (L := 0) (D := y K^2*Q*T) (by rw [mul_zero,sub_zero,hT]; ring)
  rw [hh,map_mul,map_mul,map_pow,border_y,h.second] at hdiv
  refine contradiction h.monic.ne_zero h.degree hz hf hd h.jn hs ⟨S,?_,?_,hdiv⟩
  · rw [hd']
    by_cases hn : S = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr hdS
  rw [hd',ht,he,zero_mul,zero_mul]

omit [IsAlgClosed K] in
theorem eighths (h : Chart P Q 4 5 15 4 9) (t : Tie P Q 4 5 9 13 8)
    (c : Cut 4 5 15 4 9 13 8 3 19) (s : Split P Q H 4 5 9 13 8)
    (hz : (col H).rootMultiplicity 0 = 1) (hv : Tests P Q) : False := by
  obtain ⟨a,b,J,ha,_,g⟩ := normalized_child h t c s
  obtain ⟨d,hd,hf⟩ := shape s hz
  exact last g ((GD.unit_order (s.col_ne t.bp) 0).trans hz) hd hf (lifted t hv ha b)

theorem exclude (g : Branch P Q H z 75 4 5 60 15 5 1 15 4 9) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g (γ := 6) rfl rfl
  obtain ⟨hk,hl⟩ := g.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨h₀,hc⟩ := Cover.positive_zero g
  obtain ⟨P,Q,R,h',_⟩ := unit_preserving h (by decide) (by decide) h₀ (by omega) (by decide)
  obtain ⟨U,V,a,b,d,e,path,h'',t,c,he|⟨hlt,H,s,hm⟩⟩ := (h'.chart hk (by decide)).resolve
  · exact absurd (h''.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h'' (n := 15) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 4 5 15 4 15 0 1 9 =
    [⟨1,2,21,7,1,[4]⟩,⟨3,2,3,5,5,[1,1]⟩,⟨6,5,21,14,4,[1]⟩,⟨13,8,3,19,1,[1]⟩]
      by decide +kernel] at hL
  simp only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  obtain ⟨w,rfl,rfl⟩ := Sixfold.linear path t (by omega)
  have hv := tests h' hk (pow_ne_zero 5 g.root_ne) h₀ hl w
  rcases hL with ⟨rfl,rfl,rfl,rfl,hz,hm⟩|⟨rfl,rfl,rfl,rfl,hz,hm⟩|
    ⟨rfl,rfl,rfl,rfl,hz,hm⟩|⟨rfl,rfl,rfl,rfl,hz,_⟩
  · rw [hz] at ho
    exact half h'' t c s ho hm hv
  · rw [hz] at ho
    exact three_halves h'' t c s ho hm hv
  · rw [hz] at ho
    exact sixths h'' t c s ho hm hv
  exact eighths h'' t c s hz hv

end J2.Nine375
