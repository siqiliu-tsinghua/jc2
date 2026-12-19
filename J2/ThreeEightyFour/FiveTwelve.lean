module

public import J2.ThreeEightyFour.LightSixteen
import J2.Residue.GridTerm
import J2.Residue.WeightDescend
import J2.Poles.Forced
import J2.Opposite.Masses

/-! # A translated fourth power separates the fivefold orbit from both light points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial hiding C
open Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i N : ℕ}

open MvPolynomial in
def weight (b : K) (T : Plane K) := y K-C b*x K^4+x K^9*T

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem deep_weight (b : K) (B T : Plane K) :
    x K^36 ∣ test 9 1 0 0 (zoom 9 1 (C b*x K^(4-2)+x K^(9-2)*T)) (B*weight b G^4) := by
  rw [map_mul,map_pow]
  apply dvd_mul_of_dvd_right
  rw [show x K^36 = (x K^9)^4 by rw [← pow_mul]]
  apply pow_dvd_pow_of_dvd
  let L := test 9 1 0 0 (zoom 9 1 (C b*x K^(4-2)+x K^(9-2)*T))
  use y K+zoom 9 1 T+L G
  simp only [weight,L,test,zoom,map_add,map_sub,map_mul,map_pow,subst_C,subst_x,subst_y,
    pow_one,map_zero]
  ring

theorem seven {j : ℤ} (c : Chart P Q 2 3 68 34 7) (hp : Grid P 1 5 j) :
    ∃ b : K, ∀ (B G : Plane K) (v : K),
      Value P (B*weight b G^4*Q) 14 512 103 v → v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := c.forced (a := 9) (b := 1) (by decide +kernel) (by decide) rfl
  obtain ⟨b,T,hs⟩ := path.grid_term c hp (l := 4) (d := 9) (by decide) (by decide)
    (by intro a ha he;omega)
  refine ⟨b,fun B G v hv => ?_⟩
  have ht : Carry (center 0 P) (center 0 Q) U V 0
      (MvPolynomial.C b*x K^(4-2)+x K^(9-2)*T) := by
    simp only [center,map_zero,add_zero,subst_id]
    exact hs
  exact ht.early (d := 36) (G := B*weight b G^4) (i := 103) (N := 512)
    (by simpa [center] using hv) (by decide) t.ap t.bp t.first t.second
    (deep_weight b B T) (by decide) (by decide)

open MvPolynomial in
def probe (z a : K) := y K * (y K - C z - C a*x K)^4

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem probe_test (z a b : K) (T : Plane K) :
    ∃ B, test 1 5 z a T (probe z (a+b)) = x K^4 * (B*weight b T^4) := by
  refine ⟨test 1 5 z a T (y K),?_⟩
  simp only [probe,weight,test,map_add,map_mul,map_sub,map_pow,subst_C,subst_x,subst_y]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem probe_level (z a : K) :
    Level (dir 1 1) (probe z a) 5 ∧ border (probe z a) = X*(X-Polynomial.C z)^4 := by
  constructor
  · have hC : Bound (dir 1 1) (MvPolynomial.C z) 1 := (bound_C (dir 1 1) z).mono (by decide : (0:ℤ) ≤ 1)
    exact (bound_y K (dir 1 1)).mul
      ((((bound_y K _).sub hC).sub ((bound_x K _).C_mul a)).pow 4)
  simp [probe]

theorem five (h : Exterior 2 3 16 7 16 72 1 P Q f J)
    (hp : Level (dir 1 1) P 32) (hq : Level (dir 1 1) Q 48)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2) : False := by
  obtain ⟨U,V,H,a,b,d,e,L,path,c,t,u,sp,ho,hm⟩ := h.index.choices hz
    (h.toFace.chart hz (by decide)) (Sixteenths.parent h.toFace h₀ z) (by decide +kernel)
  rw [show (live 2 3 16 7 2 0 1 12).filter (compatible 2 3 16 72) =
      [⟨1,5,68,34,7,[1]⟩] by decide +kernel,List.mem_singleton,Choice.mk.injEq] at hm
  obtain ⟨rfl,rfl,rfl,rfl,h₇,hm⟩ := hm
  have hc : Chart (focus 1 5 24 U) (focus 1 5 36 V) 2 3 68 34 7 := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      c.child t u sp 0 h₇ (by decide)
  have hg : Grid (focus 1 5 24 U) 1 5 (-24) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one U).zero_child t.first
  obtain ⟨β,hβ⟩ := seven hc hg
  obtain ⟨α,T,hs⟩ := path.carry
  obtain ⟨hl,he⟩ := probe_level z (α+β)
  obtain ⟨v,hv,hn⟩ := response h (.inr rfl) hp hq hz h₀ hl he
  obtain ⟨B,hB⟩ := probe_test z α β (zoom 1 5 T)
  obtain ⟨w,x,m,hx,hp,hr,hw⟩ := hs.weight_child hv hn c.rp c.kp t sp hB
    (j := 103) (M := 512) rfl (by decide) (by decide)
  by_cases hw₀ : w = 0
  · subst w
    rw [h₇] at hr
    subst m
    exact hx (hβ B _ x (by simpa [center] using hw))
  have hi : m = 1 := by
    rw [← hr,← GD.unit_order (sp.col_ne t.bp),ho.order hw₀] at hp ⊢
    have he := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hp,rfl⟩
    simpa only [hm,List.mem_singleton] using he
  rw [hi] at hw
  obtain ⟨A,R,g,ha,he⟩ := hw
  have := g.power_weight (by decide) ha (by decide) (he.trans_ne hx)
    (((c.focus_source t u).multiple (B*weight β (zoom 1 5 T)^4)).centered w) (by decide)
  norm_num at this

end J2.ThreeEightyFour.Twelve
