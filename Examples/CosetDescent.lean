module

public import HigherToposTheory.Chapter7.CosetDescent
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.TypeTags.Hom

/-! # A character defeated by the nonsplit quotient C₄ → C₂ -/
@[expose] public section
open CategoryTheory HigherToposTheory.CosetDescent
namespace HigherToposTheory.CosetDescentExamples
local instance (n : ℕ) : Fintype (Multiplicative (ZMod (n+1))) := inferInstanceAs (Fintype (Fin (n+1)))
local instance (n : ℕ) : DecidableEq (Multiplicative (ZMod (n+1))) := inferInstanceAs (DecidableEq (Fin (n+1)))
abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)
def quotientMap : C4 →* C2 where
  toFun g := Multiplicative.ofAdd (g.toAdd.val : ZMod 2)
  map_one' := rfl
  map_mul' := by decide
theorem onto : Function.Surjective quotientMap := by change ∀ y, ∃ x, quotientMap x = y; decide

/-- The quotient in the example is not a semidirect product. -/
theorem nonsplit : ¬∃ s : C2 →* C4, quotientMap.comp s = MonoidHom.id C2 := by
  rintro ⟨s,hs⟩
  let b : C2 := Multiplicative.ofAdd 1
  have hb : b*b = 1 := by decide
  have hc : ∀ x : C4, x*x = 1 → quotientMap x = 1 := by decide
  have h := hc (s b) (by rw [← map_mul, hb, map_one])
  have e : quotientMap (s b) = b := DFunLike.congr_fun hs b
  exact (by decide : (1 : C2) ≠ b) (h.symm.trans e)

def generator : C4 := Multiplicative.ofAdd 1
def half : quotientMap.ker := ⟨generator * generator, by decide⟩
local instance : DecidablePred (· ∈ quotientMap.ker) := fun g ↦ inferInstanceAs (Decidable (quotientMap g = 1))
def char : quotientMap.ker →* C2 where
  toFun g := Multiplicative.ofAdd ((g.val.toAdd.val / 2 : ℕ) : ZMod 2)
  map_one' := rfl
  map_mul' := by decide

theorem cannot_extend (f : C4 →* C2) : f.comp quotientMap.ker.subtype ≠ char := by
  intro h
  have q := DFunLike.congr_fun h half
  have h2 : ∀ x : C2, x*x=1 := by decide
  change f (generator * generator) = char half at q
  rw [map_mul,h2] at q
  exact (by decide : (1 : C2) ≠ char half) q

/-- Nonextension even up to a natural isomorphism, as required for mapping groupoids. -/
theorem no_extension_iso (F : SingleObj C4 ⥤ SingleObj C2) :
    ¬ Nonempty ((SingleObj.mapHom _ _ quotientMap.ker.subtype ⋙ F) ≅
                 SingleObj.mapHom _ _ char) := by
  rintro ⟨η⟩
  let f := (SingleObj.mapHom C4 C2).symm F
  apply cannot_extend f
  apply MonoidHom.ext
  intro x
  let j := SingleObj.star quotientMap.ker
  let z : C2 := η.hom.app j
  have h := η.hom.naturality (X:=j) (Y:=j) x
  change z * f x.val = char x * z at h
  rw [mul_comm (char x) z] at h
  exact @mul_left_cancel C2 _ _ z (f x.val) (char x) h

/-- The exact nonsplit quotient admits descent on the total groupoid nevertheless. -/
noncomputable def descent : (SingleObj C4 ⥤ SingleObj C2) ≌ (Total quotientMap ⥤ SingleObj C2) :=
  mappingComparison quotientMap _

theorem no_total_extension (F : Total quotientMap ⥤ SingleObj C2) :
    ¬ Nonempty (((kernel quotientMap ⋙ Grothendieck.ι (action quotientMap) ()) ⋙ F) ≅
      (SingleObj.mapHom _ _ char)) := by
  rintro ⟨e⟩
  let E := descent
  let H := E.inverse.obj F
  let i := kernel quotientMap ⋙ Grothendieck.ι (action quotientMap) ()
  have a : i ⋙ forget quotientMap = SingleObj.mapHom _ _ quotientMap.ker.subtype := by
    change (kernel quotientMap ⋙ (Grothendieck.ι (action quotientMap) () ⋙ forget quotientMap)) = _
    exact kernel_square quotientMap
  have b : forget quotientMap ⋙ H ≅ F := E.counitIso.app F
  apply no_extension_iso H
  refine ⟨CategoryTheory.Functor.isoWhiskerRight (eqToIso a.symm) H ≪≫ CategoryTheory.Functor.associator i _ H ≪≫
    CategoryTheory.Functor.isoWhiskerLeft i b ≪≫ e⟩

end HigherToposTheory.CosetDescentExamples
