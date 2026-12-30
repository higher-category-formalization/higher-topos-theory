module

public import HigherToposTheory.Chapter7.VariableCosetDescent
public import Examples.CosetDescent

/-! # A varying coefficient with kernel sections but no global section -/
@[expose] public section
open CategoryTheory
namespace HigherToposTheory.VariableCosetDescentExamples
open VariableCosetDescent CosetDescent CosetDescentExamples

abbrev coefficient : SingleObj C4 ⥤ SingleObj C2 := SingleObj.mapHom _ _ quotientMap
abbrev residual : C2 →* C2 := MonoidHom.id C2

/-- Over the trivial kernel an object of the category of lifts really exists. -/
def kernelSection : Lifts (kernelLabel residual) coefficient :=
  ⟨(Functor.const _).obj (SingleObj.star C4), by
    intro x y f
    change (1 : C2) = (f : residual.ker).val
    exact f.property.symm⟩

/-- A global lift would actually split C₄ → C₂, not merely produce a map on components. -/
theorem noSection : ¬ Nonempty (Lifts (𝟭 (SingleObj C2)) coefficient) := by
  rintro ⟨F⟩
  apply nonsplit
  let s : C2 →* C4 := (SingleObj.mapHom C2 C4).symm F.val
  refine ⟨s,MonoidHom.ext (fun g => ?_)⟩
  exact F.2 (x := SingleObj.star C2) (y := SingleObj.star C2) g

/-- Thus fiberwise nonemptiness does not give a vertically coherent residual section. -/
theorem noTotalSection : ¬ Nonempty (Lifts (forget residual) coefficient) := by
  rintro ⟨F⟩
  exact noSection ⟨(recover coefficient residual).obj F⟩

end HigherToposTheory.VariableCosetDescentExamples
