module

public import J2.TwoRoots.End
public import J2.Poles.Short
public import J2.Poles.MonicChart
public import J2.Poles.PrincipalBound
public import J2.Residue.Concentrate

/-! # The direct 4/3 terminal when the transfer step is insufficient

The short-remainder inequality detects the residue at 4q. It forces
the same two bounds as the full-step argument, including at q = 4.
-/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H U V R : Plane K} {z : K} {g M D k q l : ℕ}

theorem short_residue (hc : Chart P Q 2 3 D 3 k)
    (ht : Table P Q R (2*D) (3*D) 5) (t : Tie P Q 2 3 k 4 3)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q)
    (hm : 4 ≤ k) (hu : k ≤ 2*l) (hl : 3*l < 2*k) (hg : 2*k-1 ≤ k+l+3) :
    entry R (4*q) (2*D-1) ≠ 0 := by
  obtain ⟨J,hJ,he⟩ := hc.equation
  have hs : Source P Q (2*D) (3*D) 3 :=
    ⟨J,by rw [he,show (↑(2*D:ℕ)+(↑(3*D:ℕ):ℤ)-3).toNat = (2+3)*D-3 by omega]⟩
  have ho : (border P).rootMultiplicity 0 = 2*k := by rw [row_order_zero,hc.first.ord]
  have hw := ht.poly.concentrate (by omega) (by omega : 0 < 2*q) (by omega) ho hs (by omega)
    (i := 4*q) (by rw [show (↑(2*D:ℕ)+(↑(4*q:ℕ):ℤ)-↑(3*D:ℕ)) = 1 by omega]; omega)
    (N := 10*D) (by omega)
  have hj := t.end_eqn he (d := 1) (by omega) (by decide) (by omega)
  norm_num only [Nat.cast_ofNat] at hj
  rw [← slice_coeff]
  refine hw.square_nonzero t.ap t.bp t.coprime t.first t.second (by omega) (by omega)
    (hc.first.column_degree t.ap t.bp t.first) (hc.second.column_degree t.ap t.bp t.second)
    ?_ hj hm hu hl hg
  exact div_ne_zero (mul_ne_zero (by norm_num) hJ) (by norm_num)

theorem short_lower (hc : Chart U V 2 3 D 3 k)
    (ht : Table U V R (2*D) (3*D) 5) (t : Tie U V 2 3 k 4 3)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q) (hw : entry R (4*q) (2*D-1) ≠ 0)
    (hm : Moved P Q U V) :
    ∃ F G, Moved P Q F G ∧ Band F (2*D) (2*k) ∧ Band G (3*D) (3*k) ∧
      ∃ J : K, J ≠ 0 ∧ jac (rev (2*D) F) (rev (3*D) G) = C J*x K^1 := by
  have dp := hc.dp
  obtain ⟨J,_,he⟩ := hc.equation
  have hs : Source U V (2*D) (3*D) 3 :=
    ⟨J,by rw [he,show (↑(2*D:ℕ)+(↑(3*D:ℕ):ℤ)-3).toNat = (2+3)*D-3 by omega]⟩
  let A := fun F G => Moved P Q F G ∧ Chart F G 2 3 D 3 k ∧ (border F).natDegree = 2*D ∧
    Bound (inward 4 3) F (-(4*(↑(2*k:ℕ):ℤ))) ∧ Bound (inward 4 3) G (-(4*(↑(3*k:ℕ):ℤ)))
  obtain ⟨F,G,⟨hm',h,hf,hu,hv⟩,hp⟩ := ht.equality_lower (by omega) hs (by omega)
    (G := 8*D) (H := 12*D) (by omega) (by omega) (by omega) hw
    (d := 4*D+4) (by omega) (by
      rw [show (↑(8*D:ℕ)+(↑(4*D+4:ℕ):ℤ)-↑(12*D:ℕ)) = 4 by omega]; omega)
    (l := 1) (by omega) A ⟨hm,hc,ht.monic.border_degree,t.first,t.second⟩ (by
      rintro F G i z hi _ ⟨m,g,h₀,h₁,h₂⟩
      have hi' : 0 < i := by omega
      have hb := bound_shiftY (w := inward 4 3) (n := i)
        (by rw [inward_zero,inward_one]; omega) z
      exact ⟨m.shift _ hi',g.move hi' _,by rw [border_shear _ hi',h₀],
        h₁.subst (bound_x _ _) hb,h₂.subst (bound_x _ _) hb⟩)
    (k := 5) (by decide) (by decide) ht.first
  have hq := h.guide (by omega) (by decide) hf hp
  obtain ⟨L,hL,hj⟩ := h.equation
  simp only [Level,dir_one,Nat.cast_one,mul_one] at hp hq
  exact ⟨F,G,hm',⟨hp,hu,h.first⟩,⟨hq,hv,h.second⟩,L,hL,
    reverse_source hp hq hj (by omega)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Band.C_mul {a : K} (h : Band U D k) (ha : a ≠ 0) : Band (C a*U) D k :=
  ⟨h.high.C_mul a,h.low.C_mul a,h.start.C_mul ha⟩

theorem exclude_short (h : Branch P Q H z g 2 3 M D 4 1 D 3 k)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q) (hg : g = 4*D)
    (hm : 4 ≤ k) (hu : k ≤ 2*l) (hl : 3*l < 2*k) (hcap : 2*k-1 ≤ k+l+3)
    (hs : Sieve.children 2 3 D 3 k (Sieve.survives 2 3 k) = false) : False := by
  obtain ⟨A,B,hAB,hc,hA,hB,hdeg⟩ := h.column_input (γ := 5) rfl (by omega)
  obtain ⟨a,ha,g',h₀⟩ := hc.make_monic hdeg
  obtain ⟨U,V,path,u,t⟩ := g'.forced (a := 4) (b := 3) hs (by decide) (by omega)
  obtain ⟨R,ht⟩ := path.table (hA.C_mul a) hB (by omega) (by decide) (by decide) h₀
  have hh := short_residue u ht t hd hk hm hu hl hcap
  have hm' : Moved (C a*reindex (mixed 4 1) (↑(2*D:ℕ)) 1 P)
      (reindex (mixed 4 1) (↑(3*D:ℕ)) 1 Q) (C a*A) B := by
    obtain ⟨p,hp,he,hf⟩ := hAB
    exact ⟨p,hp,by rw [he,map_mul,subst_C]; rfl,hf⟩
  obtain ⟨F,G,⟨p,hp,he,hf⟩,hF,hG,J,hJ,hj⟩ := short_lower u ht t hd hk hh (hm'.path path)
  obtain ⟨s,hp'⟩ := Coords.choose p hp
  rw [hp'] at he hf
  refine contradiction_of_band (s := s) h hd hk (mul_ne_zero (inv_ne_zero ha) hJ) ?_ hf
    (hF.C_mul (inv_ne_zero ha)) hG ?_
  · rw [he,map_mul,subst_C,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    rfl
  · rw [rev,reindex_C_mul,jac_C_mul_left,← rev,hj,← mul_assoc,← map_mul]

theorem exclude_180 (h : Branch P Q H z 60 2 3 45 15 4 1 15 3 11) : False :=
  exclude_short h (q := 4) (l := 7) rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

end J2.TwoRoots
