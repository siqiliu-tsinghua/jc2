module

public import J2.FourHundred.QuarticOrbitLayer
public import J2.Residue.Descend

/-! # The two conjugate centers in a split with denominator two -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

variable {D c a₁ d e M : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem shift_weight (path : Shifts 2 5 c k P Q U V) (hm : 0 < m)
    (hv : Value (P^2) (G*Q) m N i v) : ∃ W, Value (U^2) (W*V) m N i v := by
  obtain ⟨α,T,hg⟩ := path.carry_powers
  have h := hg 2 1 (G:=G) (m:=m) (N:=N) (i:=i) (v:=v) hm (by rwa [pow_one])
  rw [pow_one] at h
  exact ⟨_,h⟩

omit [CharZero K] [IsAlgClosed K] in
theorem shift_constant (path : Shifts 2 5 c k P Q U V) (hm : 0 < m)
    (hv : Value (P^2) Q m N i v) : Value (U^2) V m N i v := by
  obtain ⟨α,T,hg⟩ := path.carry_powers
  have h := hg 2 1 (G:=1) (m:=m) (N:=N) (i:=i) (v:=v) hm (by rwa [one_mul,pow_one])
  rwa [map_one,one_mul,pow_one] at h

structure Half (P Q U V : Plane K) (f : K[X]) (c k a d e : ℕ) : Prop where
  path : Shifts 2 5 c (2*k) P Q U V
  kp : 0 < k
  odd : 2 ∣ a+1
  tie : Tie U V 2 5 (2*k) a 2
  sheet : Layer (focus a 2 (2*(2*k)) U) (focus a 2 (5*(2*k)) V) f (2*k) d e
  nz : f.rootMultiplicity 0 = 0
  site : ∃ t : K, t ≠ 0 ∧ f.rootMultiplicity t = k
  orders : ∀ t, 0 < f.rootMultiplicity t → f.rootMultiplicity t = k

omit [IsAlgClosed K] in
theorem Half.read (h : Half P Q U V f c k a₁ d e) (hv : Value (P^2) Q (2*(2*(2*k))) N i 0)
    (hj : j+a₁*(5*(2*k)) = 2*i+a₁*(2*(2*(2*k))-1))
    (hN : a₁*(2*(2*(2*k)))+(a₁*(5*(2*k))+M) ≤ 2*N)
    (hm : j < M) (ho : Odd j) (he : Even M) (hd : d < e*k) :
    ∃ A B : Plane K, Chart A B 2 5 d e k ∧ Value (A^2) B (4*k) M j 0 := by
  have hk := h.kp
  obtain ⟨z,hz,hz'⟩ := h.site
  have t := h.tie
  have w := (shift_constant h.path (by omega) hv).next (by omega) t.ap t.bp
    (t.first.inward_power 2) t.second hj hN
  change AtIndex (focus a₁ 2 (2*(2*(2*k))) (U^2)) (focus a₁ 2 (5*(2*k)) V)
    (2*(2*(2*k))) M j 0 at w
  rw [t.first.focus_power,show 2*(2*(2*k)) = 4*(2*k) by omega] at w
  refine ⟨_,_,h.sheet.chart z hz' hd,h.sheet.conjugate hm ho he ?_ ?_ hz hz' w⟩
  · rw [← t.first.focus_power]
    exact symmetric (t.first.inward_power 2) h.odd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · exact symmetric t.second h.odd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

omit [CharZero K] in
theorem Half.early (h : Half P Q U V f c k a₁ d e)
    (hv : Value (P^2) (G*Q) (2*(2*(2*k))) N i v)
    (hj : 2*i+a₁*(2*(2*(2*k))-1) < l+a₁*(5*(2*k)))
    (hN : a₁*(2*(2*(2*k)))+(a₁*(5*(2*k))+M) ≤ 2*N)
    (hm : l ≤ M) (hd : d < e*k)
    (other : ∀ {A B W : Plane K} {j : ℕ} {u : K}, Chart A B 2 5 d e k → j < l →
      Value (A^2) (W*B) (4*k) M j u → u = 0) : v = 0 := by
  have hk := h.kp
  obtain ⟨G',hv'⟩ := shift_weight h.path (by omega) hv
  by_contra hn
  obtain ⟨j,W,hj',hw⟩ := through h.tie (by omega) hv' hn hN
  have ht := h.sheet
  obtain ⟨b,hb,hb'⟩ := ht.sum (by omega) hw
  apply hn
  rw [← hb]
  apply Finset.sum_eq_zero
  intro t hpos
  have hr := (mem_roots ht.monic.ne_zero).mp (Multiset.mem_toFinset.mp hpos)
  have ho := h.orders t ((rootMultiplicity_pos ht.monic.ne_zero).mpr hr)
  have hu := hb' t hr
  rw [ho,map_mul] at hu
  exact other (ht.chart t ho hd) (by omega) hu

theorem half (path : Shifts 2 5 c (2*k) P Q U V) (hk : 0 < k) (ha : 2 ∣ a₁+1)
    (h : Chart U V 2 5 D c (2*k)) (t : Tie U V 2 5 (2*k) a₁ 2)
    (u : Cut 2 5 D c (2*k) a₁ 2 d e) (s : Split U V H 2 5 (2*k) a₁ 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 ((col H).rootMultiplicity 0))
    (hz : (col H).rootMultiplicity 0 = 0) (hl : Opposite.masses L = [k]) :
    Half P Q U V (GD.unitLeading (col H)) c k a₁ d e := by
  have hn := s.col_ne t.bp
  obtain ⟨z,hz',he⟩ := Cluster.realize hn ho (show k ∈ Opposite.masses L by simp [hl])
  refine ⟨path,hk,ha,t,layer h t u s,(GD.unit_order hn _).trans hz,
    ⟨z,hz',(GD.unit_order hn _).trans he⟩,?_⟩
  intro w hw
  rw [GD.unit_order hn] at hw ⊢
  exact ho.order_of_singleton hn hz hl hw

theorem singles (h : Chart P Q 2 5 6 9 1) :
    ∃ A B, Shifts 2 5 9 1 P Q A B ∧ Chart A B 2 5 6 9 1 ∧ Tie A B 2 5 1 11 2 :=
  h.forced (by decide +kernel) (by decide) rfl

theorem single_low (h : Chart P Q 2 5 6 9 1) (hi : i < 11)
    (hv : Value (P^2) (G*Q) 4 128 i v) : v = 0 := by
  obtain ⟨_,_,path,_,t⟩ := singles h
  obtain ⟨T,hT⟩ := shift_weight path (by decide) hv
  exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
    (p:=0) (G:=T) (by rwa [pow_zero,one_mul]) (by omega) (by decide)

theorem double (h : Chart P Q 2 5 4 5 2) :
    ∃ U V f, Half P Q U V f 5 1 1 6 9 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 5 4 5 2 0 1 2 = [⟨1,2,6,9,0,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  exact ⟨_,_,_,half path (k:=1) (by decide) (by decide) g t c s ho h₀ hl⟩

theorem double_low (h : Chart P Q 2 5 4 5 2) (hi : i < 7)
    (hv : Value (P^2) (G*Q) 8 128 i v) : v = 0 := by
  obtain ⟨_,_,_,x⟩ := double h
  exact x.early hv (l:=11) (M:=128) (by omega) (by decide) (by decide) (by decide)
    (fun g hlt hv => single_low g hlt hv)

theorem Half.before (h : Half P Q U V f 7 2 9 4 5) (hi : i < 26)
    (hv : Value (P^2) (G*Q) 16 512 i v) : v = 0 :=
  h.early hv (l:=7) (M:=128) (by omega) (by decide) (by decide) (by decide)
    (fun g hlt hv => double_low g hlt hv)

theorem Half.impossible (h : Half P Q U V f 7 2 9 4 5)
    (hv : Value (P^2) Q 16 512 26 0) : False := by
  obtain ⟨_,_,g,hw⟩ := h.read hv (j:=7) rfl (M:=128) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨_,_,_,x⟩ := double g
  obtain ⟨_,_,g',hw'⟩ := x.read hw (j:=11) rfl (M:=128) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨_,_,path,c,t⟩ := singles g'
  exact single c t (shift_constant path (by decide) hw')

end J2.FourHundred.QuarticOrbit
