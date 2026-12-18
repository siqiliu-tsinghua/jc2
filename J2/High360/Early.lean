module

public import J2.NineTwelve.Nine
public import J2.NineTwelve.Twelve
public import J2.Residue.FirstIndex

/-! # Delays below the thirteenth residue at the two different splits -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

open NineTwelve Cluster CommonRow
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem first_min {a b : ℕ} (hv : Value P (G*Q) m N i w) (hn : w ≠ 0)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hg : x K^l ∣ zoom a b G) (ht : a*m+(l+a*n) ≤ b*N) :
    l+a*n ≤ b*i+a*(m-1) := by
  exact hv.zoom_min hn hm ha hb hp (by
    rw [map_mul,expand_focus hq,pow_add]
    exact mul_dvd_mul hg (dvd_mul_right _ _)) ht

open TwinNine

theorem delay9 (h : Face 2 3 12 3 24 P Q f J) (hz : f.rootMultiplicity 0 = 9)
    (hi : Index 2 3 12 57 P Q f 52)
    (hv : Value (center 0 P) (G*center 0 Q) 18 180 i w)
    (hg : x K^l ∣ zoom 1 1 G) (hl : l ≤ 1) (hw : i ≤ 12+l) : w = 0 := by
  obtain ⟨U,V,H,u,a,path,hc,t,hd,s,ha,hb,hne⟩ := resolve CoupledNines.approach h hz hi
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t le_rfl
  have hs := stage h hz path hc t hd s ha hb hne
  let A := focus 1 1 18 (center 0 P)
  let B := focus 1 1 27 (center 0 Q)
  have ht : Source A B 6 9 2 := ⟨J,by norm_num; exact hs.equation⟩
  have hp : border A = C ((amplitude f 9 0)^2)*((X-C u)^16*(X-C a)^2) := by
    rw [hs.first,stem,pair,mul_pow,map_pow,mul_pow,← pow_mul]
  obtain ⟨U,V,path',_,t'⟩ := hs.chart.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path' t' (by decide)
  by_contra hn
  have h₁ := first_min hv hn (by decide) t.ap t.bp t.first t.second hg (by omega)
  obtain ⟨S,hS⟩ := hg
  have h₂ := weighted hv (by decide) t.ap t.bp t.first t.second hS
    (j := i-(10+l)) (M := 30) (by omega) (by omega)
  have h₃ := AtIndex.only (k := 16) (l := 2) h₂ (by decide) (by decide) (by omega)
    (pow_ne_zero 2 hs.hu) hne hp (ht.multiple S) (by decide) (by norm_num; omega)
  rw [map_mul] at h₃
  have h₄ := first_min h₃ hn (by decide) t'.ap t'.bp t'.first t'.second
    (l := 0) (by simp) (by decide)
  omega

theorem delay12 (h : Face 2 3 12 3 24 P Q f J) (hz : f.rootMultiplicity b = 12)
    (h₃ : f.rootMultiplicity t = 3) (hi : Index 2 3 12 57 P Q f 52)
    (hv : Value (center b P) (G*center b Q) 24 180 i w)
    (hg : x K^l ∣ zoom 5 7 G) (hl : l ≤ 5) (hw : 7*i < 91+l) : w = 0 := by
  obtain ⟨_,U,V,H,L,path,hc,tie,hu,s,h₀,ho,hl'⟩ := force h hz h₃ hi
  obtain ⟨rfl,rfl⟩ := Sixfold.same path tie (by decide)
  obtain ⟨hm,hd,hp,_⟩ := s.normalized tie
  have hJ := inward_source tie.first tie.second (path.keep (h.centered b))
  norm_num at hJ
  rw [← map_mul] at hJ
  have hj : Source (focus 5 7 24 (center b P)) (focus 5 7 36 (center b Q)) 48 72 16 := ⟨7*J,hJ⟩
  by_contra hn
  have h₁ := first_min hv hn (by decide) tie.ap tie.bp tie.first tie.second hg (by omega)
  obtain ⟨S,hS⟩ := hg
  obtain ⟨B,R,hr,he⟩ := weighted hv (by decide) tie.ap tie.bp tie.first tie.second hS
    (j := 7*i-(65+l)) (M := 150) (by omega) (by omega)
  obtain ⟨a,ha,hf⟩ := hp
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hf
  have hn' := s.col_ne tie.bp
  have ht := hr.select_power (z := 0) (k := 10) (i := 7*i-(65+l))
    (by rw [hb,order_pow hm.ne_zero,GD.unit_order hn',h₀]) (by decide) (by decide)
    (by omega) (hj.multiple S) (by
      intro a hne hpos
      have hs := (s.column_gaps tie.coprime).mass hn' hne
      rw [h₀,s.degree tie.bp] at hs
      rw [hb,order_pow hm.ne_zero,GD.unit_order hn'] at hpos ⊢
      rw [show (col H).rootMultiplicity a = 1 by omega]
      constructor <;> norm_num
      omega)
  rw [he,map_mul] at ht
  have hh := hc.child tie hu s 0 h₀ (by decide)
  obtain ⟨U,V,path',_,tie'⟩ := hh.forced (a := 13) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨W,_,hw'⟩ := path'.weighted ht (by decide)
  have h₄ := first_min hw' hn (by decide) tie'.ap tie'.bp tie'.first tie'.second
    (l := 0) (by simp) (by decide)
  omega

end J2.High360
