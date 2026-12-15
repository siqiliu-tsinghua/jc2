module

public import J2.OuterFour.Support

/-! # The second coefficient of the cube root has at worst double poles at the fourfold roots -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L D M f u v : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

omit [CharZero K] [IsAlgClosed K] in
theorem cube_two (T : Plane K) :
    coeffX (T^3) 2 = 3*border T*((coeffX T 1)^2+border T*coeffX T 2) := by
  rw [pow_succ,sq]
  simp only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,coeffX_zero]
  ring

def Covers (g D : K[X]) : Prop := ∀ z, g.rootMultiplicity z = 4 → 2 ≤ D.rootMultiplicity z

theorem Split.poles (h : Split g L j) (s : Stage P Q a g)
    (he : lower P-T^3 = x K^2*W) (hd : Covers g D) :
    stem a g ∣ border W ∧ stem a g^2 ∣ border W*D := by
  by_cases hn : border W = 0
  · simp [hn]
  have hr : PowerRow 3 (lower P) 2 (border W) := ⟨by decide,hn,T,W,he,rfl⟩
  have ho (z : K) : g.rootMultiplicity z ≤ (border W).rootMultiplicity z ∧
      2*g.rootMultiplicity z ≤ (border W).rootMultiplicity z+D.rootMultiplicity z := by
    by_cases hz : 0 < g.rootMultiplicity z
    · rcases h.cases hz with hm|hm
      · obtain ⟨V,hv⟩ := TwoHundred.satellite (s.child z 1 hm (by decide))
        have := hv.order hr (by decide) (by decide) (by decide)
        omega
      have hc := s.child z 4 hm (by decide)
      have hv : PowerContact 3 (lower P) z (3*4) 1 3 (center z (lower P)) :=
        ⟨hc.first,(TwoHundred.central_tie hc).first,fun h' => h'.at_center _⟩
      have := hv.order hr (by decide) (by decide) (by decide)
      have := hd z hm
      omega
    omega
  constructor
  · apply dvd_of_orders s.sn
    intro z; rw [s.ord]; exact (ho z).1
  by_cases hd' : D = 0
  · simp [hd']
  apply dvd_of_orders (pow_ne_zero _ s.sn)
  intro z
  rw [order_pow s.sn,s.ord,rootMultiplicity_mul (mul_ne_zero hn hd')]
  exact (ho z).2

theorem Split.second (h : Split g L j) (s : Stage P Q a g)
    (ht : border T = stem a g) (he : lower P-T^3 = x K^2*W)
    (hd : Covers g D) :
    ∃ A, coeffX (lower P) 2 = 3*stem a g*((coeffX T 1)^2+A) ∧ stem a g ∣ A*D := by
  obtain ⟨⟨U,hU⟩,hV⟩ := h.poles s he hd
  rw [hU,mul_assoc,sq,mul_dvd_mul_iff_left s.sn] at hV
  refine ⟨stem a g*coeffX T 2+C (3⁻¹:K)*U,?_,?_⟩
  · have hh := congrArg (fun L => coeffX L 2) he
    rw [coeffX_sub,coeffX_pad W 2 0,coeffX_zero,cube_two,ht,hU] at hh
    have hc : 3*C (3⁻¹:K) = 1 := by
      rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    linear_combination hh - stem a g*U*hc
  rw [add_mul,mul_assoc (C _)]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right hV _)

omit [IsAlgClosed K] in
theorem first_odd (s : Stage P Q a g) (hf : F.natDegree = 14) (hh : F.comp (-X) = F)
    (hb : coeffX (lower P) 1 = 3*F^2*B) :
    B.comp (-X) = -B ∧ B.natDegree ≤ 15 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have ht := reflection s 1
  rw [hb,mul_comp,mul_comp,pow_comp,hh] at ht
  norm_num at ht
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) (pow_ne_zero 2 hn))
    linear_combination ht
  have hd := degree s 1
  by_cases he : B = 0
  · simp [he]
  rw [hb,mul_assoc,← map_ofNat C,natDegree_C_mul (by norm_num),
    natDegree_mul (pow_ne_zero _ hn) he,natDegree_pow] at hd
  omega

omit [IsAlgClosed K] in
theorem second_even (s : Stage P Q a g) (hf : F.natDegree = 14) (hh : F.comp (-X) = F)
    (hb : B.comp (-X) = -B) (hd : B.natDegree ≤ 15)
    (ha : coeffX (lower P) 2 = 3*F*(B^2+A)) :
    A.comp (-X) = A ∧ A.natDegree ≤ 30 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have ht := reflection s 2
  rw [ha,mul_comp,mul_comp,add_comp,pow_comp,hh,hb,neg_sq] at ht
  norm_num at ht
  constructor
  · exact ht.resolve_right hn
  have hw : (B^2+A).natDegree ≤ 30 := by
    by_cases hz : B^2+A = 0
    · simp [hz]
    have hx := degree s 2
    rw [ha,mul_assoc,← map_ofNat C,natDegree_C_mul (by norm_num),natDegree_mul hn hz] at hx
    omega
  rw [← add_sub_cancel_left (B^2) A]
  exact (natDegree_sub_le ..).trans (max_le hw (by rw [natDegree_pow]; omega))

structure Rows (U : Plane K) (f u v : K[X]) : Prop where
  deg : f.natDegree = 7
  du : u.natDegree ≤ 7
  dv : v.natDegree ≤ 15
  first : border U = expand K 2 f^3
  one : coeffX U 1 = 3*(expand K 2 f)^2*(X*expand K 2 u)
  two : coeffX U 2 = 3*expand K 2 f*((X*expand K 2 u)^2+expand K 2 v)

theorem Split.rows (h : Split g L j) (s : Stage P Q a g)
    (hf : stem a g = expand K 2 f) (hd : Covers g D) :
    ∃ T u v, border T = stem a g ∧ x K^2 ∣ lower P-T^3 ∧
      coeffX T 1 = X*expand K 2 u ∧ Rows (lower P) f u v ∧
      expand K 2 f ∣ expand K 2 v*D := by
  obtain ⟨T,ht,W,hw⟩ := h.cube s
  obtain ⟨A,ha,hv⟩ := h.second s ht hw hd
  have hb : coeffX (lower P) 1 = 3*(stem a g)^2*coeffX T 1 := by
    rw [coeffX_eq (show x K^2 ∣ lower P-T^3 from ⟨_,hw⟩) (by decide),coeff_cube,ht]
  have hh : (stem a g).comp (-X) = stem a g := by rw [hf,expand_even]
  obtain ⟨ho,hd'⟩ := first_odd s s.sd hh hb
  obtain ⟨he,hd''⟩ := second_even s s.sd hh ho hd' ha
  obtain ⟨u,hu,du⟩ := odd_bound (n := 7) ho hd'
  obtain ⟨v,rfl⟩ := even_part he
  have hf' := s.sd
  rw [hf,natDegree_expand] at hf'
  rw [natDegree_expand] at hd''
  rw [hf,hu] at ha hb
  rw [hf] at hv
  exact ⟨T,u,v,ht,⟨W,hw⟩,hu,⟨by omega,du,by omega,by rw [s.first,hf],hb,ha⟩,hv⟩

end J2.OuterFour
