module

public import J2.FourClusters.Site

/-! # Reading the two residues at the fourfold centres -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


omit [IsAlgClosed K] in
theorem Site.angle (h : Site P Q a b l J)
    (path : Shifts 3 4 9 3 (center b P) (center b Q) U V)
    (g : Chart U V 3 4 12 9 3) (t : Tie U V 3 4 3 15 4) :
    EndForm 3 4 3 4 (initialCol U 15 4 9) (initialCol V 15 4 12) (a*(b-l)) (4*(J/3)) := by
  have hj : localJac 36 48 (center b P) (center b Q) = MvPolynomial.C J*x K^75 := by
    rw [center,localJac_subst_y,h.equation]; simp [y]
  have he := t.endForm g path h.first h.second hj (g := C a*(X-C l))
    (by rw [mul_left_comm]) (d := 3) (by decide) (by decide) (by decide)
  rw [eval_mul,eval_C,eval_sub,eval_X,eval_C] at he
  push_cast at he
  rwa [← mul_div_assoc]

theorem Site.twin (h : Site P Q a b l J) (hv : AtIndex P Q 12 200 15 v)
    (hw : AtIndex Q (P^3) 16 200 60 w) : TwinLaw (J/3) v w := by
  have hs : Source P Q 36 48 9 := ⟨J,h.equation⟩
  have hv' := hv.only (k := 9) (l := 3) (by decide) (by decide) (by decide)
    (pow_ne_zero 3 h.hn) h.sep (by rw [h.first,mul_pow,mul_pow,← pow_mul,map_pow]) hs.single
    (by decide) (by decide)
  have hw' := hw.only (k := 12) (l := 4) (by decide) (by decide) (by decide)
    (pow_ne_zero 4 h.hn) h.sep (by rw [h.second,mul_pow,mul_pow,← pow_mul,map_pow]) (hs.swap.power 3)
    (by decide) (by decide)
  rw [map_pow] at hw'
  obtain ⟨U,V,path,g,t⟩ := h.last
  have ht := h.angle path g t
  obtain ⟨R,hr,hr',hR⟩ := (hv'.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second (by decide) (by decide) ht.da
  have h₃ : Bound (inward ↑(15:ℕ) ↑(4:ℕ)) (U^3) (-((↑(15:ℕ):ℤ)*↑(27:ℕ))) :=
    (t.first.pow 3).mono (by decide)
  obtain ⟨S,hs,hs',hS⟩ := (hw'.power_path (by decide) path).leading (by decide)
    t.ap t.bp t.second h₃ (by decide) (by decide) ht.db
  have hpow : initialCol (U^3) 15 4 27 = (initialCol U 15 4 9)^3 := by
    unfold initialCol
    rw [show -((↑(15:ℕ):ℤ)*↑(27:ℕ)) = ↑(3:ℕ)* -((↑(15:ℕ):ℤ)*↑(3*3:ℕ)) by decide,
      t.first.reindex_pow,map_pow]
  rw [hpow] at hS
  exact Triple.paired ht (mul_ne_zero h.hn (sub_ne_zero.mpr h.sep)) hr hr' hR hs hs' hS

theorem Input.twin (h : Input P Q f J) (hz : f.rootMultiplicity z = 4)
    (hv : Value (center z P) (center z Q) 12 400 20 v)
    (hw : Value (center z Q) ((center z P)^3) 16 400 81 w) :
    TwinLaw (J/3) v w := by
  obtain ⟨hp,hq,a,b,l,s⟩ := sites h hz
  have h₁ : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) (center z P) (-((↑(1:ℕ):ℤ)*↑(12:ℕ))) := hp
  have h₂ : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) (center z Q) (-((↑(1:ℕ):ℤ)*↑(16:ℕ))) := hq
  exact s.twin (hv.next (by decide) (by decide) (by decide) h₁ h₂ (by decide) (by decide))
    (hw.next_power (by decide) (by decide) (by decide) h₁ h₂ (by decide) (by decide))

end J2.FourClusters
