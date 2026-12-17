module

public import J2.TwinTwelve.Cases
public import J2.TwinTwelve.Support
public import J2.TwinTwelve.Bracket
public import J2.Sixfold.Profile

/-! # The common terminal slope and the two exposed faces at a root of order seven -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Residue Cover OneForty TwoRoots Sixfold Sixfold.Last Cluster

variable {K : Type*} [Field K] {P Q H F G S U V L : Plane K} {a b c d u t r z J : K}
    {f : Polynomial K} {m n e k i j R : ℕ}

theorem seven_terminal [CharZero K] [IsAlgClosed K] (h : Chart P Q 2 3 4 3 7) : Tie P Q 2 3 7 1 2 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

theorem precap [CharZero K] (h : Cyclic P 2 (28*e)) (ha : a ≠ 0)
    (hb : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) U (-((↑(2:ℕ):ℤ)*(e*12:ℕ))))
    (he : near a t u P = near 0 0 u U)
    (ht : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) (center u (focus 2 1 (e*12) U))
      (-((↑(1:ℕ):ℤ)*(e*7:ℕ)))) :
    Read (sectionAt a t u (28*e) P) (center u (focus 2 1 (e*12) U)) 1 0 (4*e) a ∧
    Bound (dir 2 (-1)) (sectionAt a t u (28*e) P) e := by
  have h₀ : zoom 2 1 (near a t u P) = x K^(2*(e*12))*center u (focus 2 1 (e*12) U) := by
    have he' : zoom 2 1 (near 0 0 u U) = center u (zoom 2 1 U) := by
      simp only [zoom,near,center,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_zero]
      congr 2
      ring
    rw [he,he']
    rw [← Nat.cast_mul] at hb
    rw [zoom_eq hb,center,map_mul,map_pow,subst_x]
    simp [focus]
  have h₁ := Sixfold.combine h₀ ht (by decide) (by decide)
  refine ⟨read_cover h ha (by decide) (by omega) h₀,?_⟩
  have hr := read_cover h ha (by decide : 1 < 2*2)
    (n := e) (by omega : e+(2*(2*(e*12))+1*(e*7)) = 2*(28*e)) (zoom_eq h₁)
  simpa using hr.bound

theorem cap (h : Read F S 1 0 n a) : Bound (axis 0) F n := by
  have hw : dir 1 0 = axis 0 := by funext i; fin_cases i <;> rfl
  simpa [hw] using h.bound

def stretch (a : K) := (-(a^2)⁻¹*(2*a))⁻¹

theorem top_coeff [CharZero K] (h : Read F S 1 0 n a) (ha : a ≠ 0) :
    coeffX F n = Polynomial.C (a^n)⁻¹ *
      (border S).comp (Polynomial.C (stretch a)*Polynomial.X) := by
  ext j
  rw [coeffX_coeff,Polynomial.coeff_C_mul,Polynomial.comp_C_mul_X_coeff,
    h.coeff n j (by simp [wt_dir]),stretch,inv_pow]
  have hv : -(a^2)⁻¹*(2*a) ≠ 0 := by simp [ha]
  rw [mul_assoc (_ * a^n),mul_inv_cancel₀ (pow_ne_zero j hv),mul_one,
    mul_comm (entry F n j),inv_mul_cancel_left₀ (pow_ne_zero n ha)]

open Polynomial in
def relocate (a z : K) (f : K[X]) : K[X] :=
  (f.comp (X+C z)).comp (C (stretch a)*X)

structure Quintic (f : Polynomial K) : Prop where
  monic : f.Monic
  degree : f.natDegree = 5
  nz : f.eval 0 ≠ 0
  simple : ∀ w, f.rootMultiplicity w ≤ 1

open Polynomial in
theorem five_roots [CharZero K] (ha : a ≠ 0) (hd : f.natDegree = 12)
    (hz : f.rootMultiplicity z = 7) (hl : ∀ w ≠ z, f.rootMultiplicity w ≤ 1) :
    (relocate a z f).natDegree = 12 ∧ Quintic (GD.unitLeading (relocate a z f).reverse) := by
  have hv : stretch a ≠ 0 := by simp [stretch,ha]
  have hh : (relocate a z f).natDegree = 12 := by
    rw [relocate,natDegree_comp,natDegree_comp,natDegree_X_add_C,natDegree_C_mul_X _ hv,
      hd,mul_one,mul_one]
  have hn : relocate a z f ≠ 0 := fun h => by simp [h] at hh
  have hr : (relocate a z f).reverse ≠ 0 := reverse_eq_zero.not.mpr hn
  have ht (w : K) : (relocate a z f).rootMultiplicity w =
      f.rootMultiplicity (stretch a*w+z) := by
    rw [relocate,comp_assoc,add_comp,X_comp,C_comp,order_comp (z := w)
      (show f ≠ 0 from fun h => by simp [h] at hd) (by simp [hv])]
    simp
  have h₀ : ¬(relocate a z f).reverse.IsRoot 0 := by
    rw [IsRoot,← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hn
  refine ⟨hh,GD.unit_monic hr,?_,?_,?_⟩
  · rw [GD.unit_degree hr,reverse_natDegree,← row_order_zero,ht,mul_zero,zero_add,hh,hz]
  · simp [GD.unitLeading,leadingCoeff_ne_zero.mpr hr,show (relocate a z f).reverse.eval 0 ≠ 0 from h₀]
  · intro w
    rw [GD.unit_order hr]
    by_cases hw : w = 0
    · rw [hw,rootMultiplicity_eq_zero h₀]
      decide
    conv_lhs => arg 1; rw [← inv_inv w]
    rw [order_reverse _ (inv_ne_zero hw),ht]
    exact hl _ (by simp [hw,hv])

open Polynomial

structure Sevens (e : ℕ) (P : Plane K) (f : K[X]) : Prop where
  height : Bound (axis 1) P (↑(4*e:ℕ))
  side : Bound (dir 1 (-1)) P e
  top : slice P (4*e) = f^e

theorem on_seven [CharZero K] (h : Read F (center u S) 1 0 (4*e) a) (ha : a ≠ 0)
    (hs : Bound (dir 2 (-1)) F e)
    (hr : Regular (4*e) t c d F)
    (he : ∃ α, α ≠ 0 ∧ border S = C α*f^e)
    (hd : (relocate a u f).natDegree = 12) :
    ∃ p : K, p ≠ 0 ∧ Sevens e (MvPolynomial.C p*readBack t c d (4*e) F)
      (GD.unitLeading (relocate a u f).reverse) := by
  obtain ⟨α,hα,hb⟩ := he
  let q := (a^(4*e))⁻¹*α
  have hq : q ≠ 0 := by simp [q,ha,hα]
  have hh : coeffX F (4*e) = C q*(relocate a u f)^e := by
    rw [top_coeff h ha,border_center,hb,mul_comp,C_comp,pow_comp,mul_comp,C_comp,pow_comp,
      ← mul_assoc,← map_mul]
    rfl
  have hd' : (coeffX F (4*e)).natDegree = 3*(4*e) := by
    rw [hh,natDegree_C_mul hq,natDegree_pow,hd]
    omega
  have hl := hr.lead hd'
  rw [hh,reverse_mul_of_domain,reverse_C,J2.reverse_pow] at hl
  have hn : (relocate a u f).reverse.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (reverse_eq_zero.not.mpr (fun he => by simp [he] at hd))
  refine ⟨(relocate a u f).reverse.leadingCoeff⁻¹^e*q⁻¹,by simp [hn,hq],
    hr.degree.C_mul _,(hr.side hs (by decide) (by decide)).C_mul _,?_⟩
  rw [slice_scale,hl,GD.unitLeading,mul_pow,map_mul,map_pow,← mul_assoc,mul_assoc _ (C q⁻¹),
    ← map_mul,inv_mul_cancel₀ hq,map_one,mul_one,mul_comm]

set_option maxHeartbeats 800000 in
theorem Frame.seven [CharZero K] [IsAlgClosed K] (h : Frame P Q f a b J)
    (hg : Later (center a P) (center a Q) 2 1 4 3 7) :
    ∃ F G : Plane K, ∃ f t u d N, N ≠ 0 ∧ Quintic f ∧ Sevens 2 F f ∧ Sevens 3 G f ∧
      jac F G = MvPolynomial.C N*source a t u (-b) d := by
  obtain ⟨U,V,H,u,_,path,c,tie,cut,g,hz,light⟩ := hg
  obtain ⟨t,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  have hw := seven_terminal (c.child tie cut g u hz (by decide))
  obtain ⟨_,hd,hp,hq⟩ := g.normalized tie
  have hn := g.col_ne tie.bp
  have hl := light rfl
  simp only [← GD.unit_order hn] at hz hl
  obtain ⟨hw₁,hw₂⟩ := five_roots h.ne hd hz hl
  obtain ⟨h₁,s₁⟩ := precap (e := 2) (cyclic h.left) h.ne tie.first
    (Sixfold.at_line a t u P).symm hw.first
  obtain ⟨h₂,s₂⟩ := precap (e := 3) (cyclic h.right) h.ne tie.second
    (Sixfold.at_line a t u Q).symm hw.second
  have r₁ := reg h.left (cap h₁)
  have r₂ := reg h.right (cap h₂)
  obtain ⟨p,pn,pp⟩ := on_seven h₁ h.ne s₁ r₁ hp hw₁
  obtain ⟨q,qn,qq⟩ := on_seven h₂ h.ne s₂ r₂ hq hw₁
  refine ⟨_,_,_,t,u,tail a t u (-b) 0,p*q*(-J/(2:ℕ)),
    by simp [pn,qn,h.face.jn],hw₂,pp,qq,?_⟩
  rw [jac_C_mul_left,jac_C_mul_right,read_source r₁.cap r₂.cap (section_source h t u)
    r₁.bound r₂.bound,map_mul,map_mul,mul_assoc,mul_assoc]

end J2.TwinTwelve
