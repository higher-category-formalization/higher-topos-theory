module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory Limits Opposite

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasColimitsOfSize.{0, 0} D :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

/-- Inclusion of an actual sharp cell into the fat bar. -/
def markedFatBarCellInclusion (q : SemiSimplexCategory) :
    ((markedFatBarBifunctor F).obj (op q)).obj q ⟶ markedFatBar F :=
  coend.ι (markedFatBarBifunctor F) q

variable {C : Type v} [Category.{w} C] {L : MarkedSimplicialPresheafDiagram B ⥤ C} {R : C ⥤ MarkedSimplicialPresheafDiagram B}
  (adj : L ⊣ R) {Y : C}
  (f : ∀ q : SemiSimplexCategory, L.obj (((markedFatBarBifunctor F).obj (op q)).obj q) ⟶ Y)
  (hf : ∀ ⦃p q : SemiSimplexCategory⦄ (k : p ⟶ q),
    L.map (((markedFatBarBifunctor F).map k.op).app p) ≫ f p =
      L.map (((markedFatBarBifunctor F).obj (op q)).map k) ≫ f q)

private def markedFatBarTransposedDesc : markedFatBar F ⟶ R.obj Y :=
  coend.desc (fun q ↦ adj.homEquiv _ _ (f q)) (fun {p q} k ↦ by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hf k])

/-- Each left adjoint preserves the explicit coend description of the
fat bar. This applies to marked evaluation and to evaluation followed
by tensor with a sharp interval. -/
def markedFatBarMappedDesc : L.obj (markedFatBar F) ⟶ Y :=
  (adj.homEquiv _ _).symm (markedFatBarTransposedDesc F adj f hf)

/-- The recursor through the mapped coend recovers each original cell map. -/
theorem markedFatBarMappedDesc_ι (q : SemiSimplexCategory) :
    L.map (markedFatBarCellInclusion F q) ≫ markedFatBarMappedDesc F adj f hf = f q := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, markedFatBarMappedDesc, Equiv.apply_symm_apply]
  exact coend.ι_desc (F := markedFatBarBifunctor F) _ _ q

include adj in
/-- The images of the actual cells determine maps out of a left adjoint
applied to the fat bar. -/
theorem markedFatBarMapped_hom_ext {g h : L.obj (markedFatBar F) ⟶ Y}
    (H : ∀ q, L.map (markedFatBarCellInclusion F q) ≫ g =
      L.map (markedFatBarCellInclusion F q) ≫ h) : g = h := by
  apply (adj.homEquiv _ _).injective
  apply coend.hom_ext (F := markedFatBarBifunctor F)
  intro q
  change markedFatBarCellInclusion F q ≫ adj.homEquiv _ _ g =
    markedFatBarCellInclusion F q ≫ adj.homEquiv _ _ h
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, H q]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
