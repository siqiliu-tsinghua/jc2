module

public import J2.Orbit360.FibreCertificate

/-! # The two reduced systems have no solutions -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Check.Lanes

namespace Fibre
open Board Check.Lanes Check.Lanes.Form
variable {K : Type*} [Field K] {z y u v w : K}

@[local simp] theorem read0 (e : Env K) : Form.eval e 0 = (0:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 0

@[local simp] theorem read1 (e : Env K) : Form.eval e 1 = (1:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 1

@[local simp] theorem read2 (e : Env K) : Form.eval e 2 = (2:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 2

@[local simp] theorem read3 (e : Env K) : Form.eval e 3 = (3:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 3

@[local simp] theorem read4 (e : Env K) : Form.eval e 4 = (4:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 4

@[local simp] theorem read5 (e : Env K) : Form.eval e 5 = (5:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 5

@[local simp] theorem read6 (e : Env K) : Form.eval e 6 = (6:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 6

@[local simp] theorem read7 (e : Env K) : Form.eval e 7 = (7:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 7

@[local simp] theorem read8 (e : Env K) : Form.eval e 8 = (8:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 8

@[local simp] theorem read9 (e : Env K) : Form.eval e 9 = (9:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 9

@[local simp] theorem read10 (e : Env K) : Form.eval e 10 = (10:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 10

@[local simp] theorem read11 (e : Env K) : Form.eval e 11 = (11:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 11

@[local simp] theorem read12 (e : Env K) : Form.eval e 12 = (12:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 12

@[local simp] theorem read13 (e : Env K) : Form.eval e 13 = (13:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 13

@[local simp] theorem read14 (e : Env K) : Form.eval e 14 = (14:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 14

@[local simp] theorem read15 (e : Env K) : Form.eval e 15 = (15:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 15

@[local simp] theorem read16 (e : Env K) : Form.eval e 16 = (16:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 16

@[local simp] theorem read17 (e : Env K) : Form.eval e 17 = (17:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 17

@[local simp] theorem read18 (e : Env K) : Form.eval e 18 = (18:K) := by
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using Form.eval_ofNat e 18

variable [CharP K 19]

theorem no_single (hz : angle z = 0) (hu : 12*u^3 = scalarJ z)
    (he : obstruction z (-1) 0 0 0 u u u = 0) : False := by
  let e : Env K := ⟨z,0,fun _ => u⟩
  apply check_sound e _ oneSiteOk
  simp only [oneSite,lone,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl)
  · simpa [source,eval_input e (by decide : 0 < 512),e,scalarJ] using sub_eq_zero.mpr hu
  · simpa [terminal,e,angle] using hz
  simpa [last,e,obstruction,eval_input e (by decide : 0 < 512)] using he

set_option maxHeartbeats 600000 in
theorem no_triple (hz : angle z = 0) (hy : cycle y = 0)
    (hu : 12*u^3 = scalarJ z*k00 y) (hv : 12*v^3 = scalarJ z*k01 y)
    (hw : 12*w^3 = scalarJ z*k02 y)
    (he : obstruction z 16 9 14 0 (m2 y u v w) (m3 y u v w) (m4 y u v w) = 0) : False := by
  let e : Env K := ⟨z,y,fun i => if i = 0 then u else if i = 1 then v else w⟩
  apply check_sound e _ threeSitesOk
  simp only [threeSites,trio,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
  · simpa [source,f00,eval_input e (by decide : 0 < 512),e,scalarJ,k00] using sub_eq_zero.mpr hu
  · simpa [source,f01,eval_input e (by decide : 1 < 512),e,scalarJ,k01] using sub_eq_zero.mpr hv
  · simpa [source,f02,eval_input e (by decide : 2 < 512),e,scalarJ,k02] using sub_eq_zero.mpr hw
  · simpa [cub,cycle,e] using hy
  · simpa [terminal,e,angle] using hz
  simpa [last,e,obstruction,eval_input e (by decide : 0 < 512),
    eval_input e (by decide : 1 < 512),eval_input e (by decide : 2 < 512),
    M2,M3,M4,m2,m3,m4,f10,k10,f11,k11,f12,k12,
    f20,k20,f21,k21,f22,k22,
    f30,k30,f31,k31,f32,k32] using he

end Fibre

end J2.Orbit360
