module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
public import HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (n : ℕ)

private abbrev relFinalPair (b : Fin (n + 1) → B) :=
  (x ⟶[SSet.{u}] i.obj (b 0)).obj d × (F.diagram.presheaf.value (i.obj (b (Fin.last n)))).obj d

private def relativeCoefficientPack :
    (Σ k : (Σ b : Fin (n + 1) → B, markedBarConsecutiveArrows d b), relFinalPair i F x d n k.1) ≃
      Σ b : Fin (n + 1) → B, (markedExtendedBarCoefficient i F x n b).obj.obj d :=
  (Equiv.sigmaAssoc fun b _ ↦ relFinalPair i F x d n b).trans
    (Equiv.sigmaCongrRight fun b ↦
      (Equiv.sigmaEquivProd _ _).trans ((prodRotate _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (markedBarChainCoefficientEquiv ((restrict i).obj F) d n b).symm)))

/-- Relative bar words with their unrestricted input connector and original
coefficient are exactly the simplices of the original extended summands. -/
def markedBarRelativeChainCoefficientEquiv :
    MarkedBarRelativeChain i F x d n ≃
      Σ b : Fin (n + 1) → B, (markedExtendedBarCoefficient i F x n b).obj.obj d :=
  (Equiv.sigmaCongrLeft (β := fun k ↦ relFinalPair i F x d n k.1) (markedBarLabelChainEquiv d n)).trans
    (relativeCoefficientPack i F x d n)

/-- Assemble the relative chain of an original extended coefficient.
The initial connector is taken in the full category, without alteration. -/
def markedBarRelativeChainOfCoefficient (b : Fin (n + 1) → B)
    (a : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    MarkedBarRelativeChain i F x d n := by
  let a' : (x ⟶[SSet.{u}] i.obj (b 0)).obj d × (markedBarChain ((restrict i).obj F) n b).obj.obj d := a
  let p := markedBarChainCoefficientEquiv ((restrict i).obj F) d n b a'.2
  exact ⟨labelChainOfSuccessors d n b p.1, a'.1, p.2⟩

/-- Assembling the original relative chain decodes the original extended
coefficient exactly. -/
theorem markedBarRelativeChainOfCoefficient_decode (b : Fin (n + 1) → B)
    (a : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    markedBarRelativeChainCoefficientEquiv i F x d n (markedBarRelativeChainOfCoefficient i F x d n b a) =
      ⟨b, a⟩ := by
  let G := (restrict i).obj F
  let a' : (x ⟶[SSet.{u}] i.obj (b 0)).obj d × (markedBarChain G n b).obj.obj d := a
  let c := markedBarChainCoefficientEquiv G d n b a'.2
  let k := markedBarLabelChainEquiv d n (labelChainOfSuccessors d n b c.1)
  have h : k = ⟨b, c.1⟩ := (markedBarLabelChainEquiv d n).apply_symm_apply ⟨b, c.1⟩
  have h' : (⟨k, (a'.1, c.2)⟩ :
      Σ k : (Σ b : Fin (n + 1) → B, markedBarConsecutiveArrows d b), relFinalPair i F x d n k.1) =
    ⟨⟨b, c.1⟩, (a'.1, c.2)⟩ := Sigma.ext h (by rfl)
  change relativeCoefficientPack i F x d n ⟨k, (a'.1, c.2)⟩ = ⟨b, a⟩
  refine (congrArg (relativeCoefficientPack i F x d n) h').trans ?_
  exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl ((markedBarChainCoefficientEquiv G d n b).symm_apply_apply a'.2)))

namespace MarkedBarRelativeChain

variable {i F x d n}

/-- The vertical operator on a relative chain restricts the initial
connector, label word, and final coefficient by the original maps. -/
def restrictDegree {e : SimplexCategoryᵒᵖ} (a : MarkedBarRelativeChain i F x d n) (k : d ⟶ e) :
    MarkedBarRelativeChain i F x e n :=
  ⟨a.1 ⋙ degreeRestriction B k, (x ⟶[SSet.{u}] i.obj (a.1.obj 0)).map k a.2.1,
    (F.diagram.presheaf.value (i.obj (a.1.obj (Fin.last n)))).map k a.2.2⟩

/-- Restricting a relative word agrees with the original vertical
operation on its evaluated relative nerve chain. -/
theorem toRelativeCategory_restrictDegree {e : SimplexCategoryᵒᵖ} (a : MarkedBarRelativeChain i F x d n)
    (k : d ⟶ e) :
    (a.restrictDegree k).toRelativeCategory = a.toRelativeCategory ⋙ markedBarRelativeDegreeMap i F x k := by
  apply markedBarRelativeChainEquiv.injective
  change markedBarRelativeOfEvaluation (a.restrictDegree k).toRelativeCategory =
    markedBarRelativeOfEvaluation (a.toRelativeCategory ⋙ markedBarRelativeDegreeMap i F x k)
  rw [ofEvaluation_toRelativeCategory]
  have h (u : ComposableArrows (MarkedBarRelativeCategory i F x d) n) :
      markedBarRelativeOfEvaluation (u ⋙ markedBarRelativeDegreeMap i F x k) =
        (markedBarRelativeOfEvaluation u).restrictDegree k := by
    refine Sigma.ext (congrArg (u ⋙ ·) (markedBarRelativeDegreeMap_labels i F x k)) ?_
    rfl
  rw [h, ofEvaluation_toRelativeCategory]

end MarkedBarRelativeChain

/-- The original extended coefficient comparison commutes with the
actual vertical operators. -/
theorem markedBarRelativeChainOfCoefficient_naturality {e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (b : Fin (n + 1) → B) (a : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    markedBarRelativeChainOfCoefficient i F x e n b ((markedExtendedBarCoefficient i F x n b).obj.map k a) =
      (markedBarRelativeChainOfCoefficient i F x d n b a).restrictDegree k := by
  let G := (restrict i).obj F
  let a' : (x ⟶[SSet.{u}] i.obj (b 0)).obj d × (markedBarChain G n b).obj.obj d := a
  let c := markedBarChainCoefficientEquiv G d n b a'.2
  let c' := markedBarChainCoefficientEquiv G e n b ((markedBarChain G n b).obj.map k a'.2)
  have h := markedBarChainCoefficientEquiv_naturality G k n b a'.2
  have h₁ : c'.1 = fun j ↦ (b j.castSucc ⟶[SSet.{u}] b j.succ).map k (c.1 j) := congrArg Prod.fst h
  have h₂ : c'.2 = (F.diagram.presheaf.value (i.obj (b (Fin.last n)))).map k c.2 := congrArg Prod.snd h
  have h₃ : labelChainOfSuccessors e n b c'.1 = labelChainOfSuccessors d n b c.1 ⋙ degreeRestriction B k :=
    (congrArg (labelChainOfSuccessors e n b) h₁).trans
      (labelChainOfSuccessors_restrictDegree k b c.1).symm
  refine Sigma.ext h₃ (heq_of_eq ?_)
  exact Prod.ext rfl h₂

private abbrev E (d : SimplexCategoryᵒᵖ) : MarkedSSet.{u} ⥤ Type u :=
  MarkedSSet.forget.{u} ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj d

private instance : MarkedSSet.forget.{u}.IsLeftAdjoint := MarkedSSet.sharpAdjunction.isLeftAdjoint

private abbrev actualExtendedDegree :=
  (extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))

private def markedExtendedBarDegreeCoefficientIso :
    (E d).obj (actualExtendedDegree i F x n) ≅
      Σ b : Fin (n + 1) → B, (markedExtendedBarCoefficient i F x n b).obj.obj d :=
  let A := markedExtendedBarCoefficient i F x n
  ((E d).mapIso (markedExtendedBarDegreeValueIso i F x n)).trans
    ((PreservesCoproduct.iso (E d) A).trans (Types.coproductIso fun b ↦ (E d).obj (A b)))

/-- The original enriched left extension is assembled from the original
coefficient summands with no restriction on the initial connector. -/
def markedExtendedBarDegreeCoefficientInclusion (b : Fin (n + 1) → B) :
    markedExtendedBarCoefficient i F x n b ⟶
      (extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌)) :=
  Sigma.ι (markedExtendedBarCoefficient i F x n) b ≫ (markedExtendedBarDegreeValueIso i F x n).inv

private theorem markedExtendedBarDegreeCoefficientIso_inv (b : Fin (n + 1) → B)
    (a : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    (markedExtendedBarDegreeCoefficientIso i F x d n).inv ⟨b, a⟩ =
      (markedExtendedBarDegreeCoefficientInclusion i F x n b).hom.app d a := by
  let A := markedExtendedBarCoefficient i F x n
  let T := E d
  let P := Types.coproductIso (fun b ↦ T.obj (A b))
  let Q := PreservesCoproduct.iso T A
  let R := T.mapIso (markedExtendedBarDegreeValueIso i F x n)
  let ι : T.obj (A b) ⟶ (Σ b, T.obj (A b)) := ↾fun a ↦ ⟨b, a⟩
  have h : ι ≫ (P.inv ≫ Q.inv ≫ R.inv) = T.map (markedExtendedBarDegreeCoefficientInclusion i F x n b) := by
    have hP : ι ≫ P.inv = Sigma.ι (fun b ↦ T.obj (A b)) b :=
      Types.coproductIso_mk_comp_inv (fun b ↦ T.obj (A b)) b
    calc
      _ = (ι ≫ P.inv) ≫ Q.inv ≫ R.inv := (Category.assoc _ _ _).symm
      _ = Sigma.ι (fun b ↦ T.obj (A b)) b ≫ Q.inv ≫ R.inv :=
        congrArg (· ≫ Q.inv ≫ R.inv) hP
      _ = T.map (Sigma.ι A b) ≫ R.inv :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ R.inv) (ι_comp_sigmaComparison T A b))
      _ = T.map (markedExtendedBarDegreeCoefficientInclusion i F x n b) := by
        change T.map (Sigma.ι A b) ≫ T.map (markedExtendedBarDegreeValueIso i F x n).inv =
          T.map (Sigma.ι A b ≫ (markedExtendedBarDegreeValueIso i F x n).inv)
        exact (T.map_comp _ _).symm
  exact ConcreteCategory.congr_hom h a

/-- At each bidegree the original left extension is precisely the nerve
of the relative evaluated factorization category. -/
def markedExtendedBarDegreeRelativeNerveEquiv :
    ((extend i ⋙ evaluate x).obj
      ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).obj.obj d ≃
      ComposableArrows (MarkedBarRelativeCategory i F x d) n :=
  (markedExtendedBarDegreeCoefficientIso i F x d n).toEquiv.trans
    ((markedBarRelativeChainCoefficientEquiv i F x d n).symm.trans markedBarRelativeChainEquiv.symm)

/-- On an actual original summand the evaluated nerve comparison selects
its connector, its smaller label word, and its original final coefficient. -/
theorem markedExtendedBarDegreeRelativeNerveEquiv_inclusion (b : Fin (n + 1) → B)
    (a : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    markedExtendedBarDegreeRelativeNerveEquiv i F x d n
        ((markedExtendedBarDegreeCoefficientInclusion i F x n b).hom.app d a) =
      (markedBarRelativeChainOfCoefficient i F x d n b a).toRelativeCategory := by
  rw [← markedExtendedBarDegreeCoefficientIso_inv i F x d n]
  change markedBarRelativeChainEquiv.symm ((markedBarRelativeChainCoefficientEquiv i F x d n).symm
    ((markedExtendedBarDegreeCoefficientIso i F x d n).hom ((markedExtendedBarDegreeCoefficientIso i F x d n).inv
      ⟨b, a⟩))) = _
  rw [show (markedExtendedBarDegreeCoefficientIso i F x d n).hom
      ((markedExtendedBarDegreeCoefficientIso i F x d n).inv ⟨b, a⟩) = ⟨b, a⟩ from Equiv.apply_symm_apply
      (markedExtendedBarDegreeCoefficientIso i F x d n).toEquiv ⟨b, a⟩,
    ← markedBarRelativeChainOfCoefficient_decode i F x d n b a, Equiv.symm_apply_apply]
  rfl

/-- Vertical operators on the actual evaluated left extension agree with
the total relative nerve operators, across the entire coefficient coproduct. -/
theorem markedExtendedBarDegreeRelativeNerveEquiv_naturality {e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (a : ((extend i ⋙ evaluate x).obj
      ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).obj.obj d) :
    markedExtendedBarDegreeRelativeNerveEquiv i F x e n
      (((extend i ⋙ evaluate x).obj
        ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).obj.map k a) =
      markedExtendedBarDegreeRelativeNerveEquiv i F x d n a ⋙ markedBarRelativeDegreeMap i F x k := by
  obtain ⟨⟨b, w⟩, rfl⟩ := (markedExtendedBarDegreeCoefficientIso i F x d n).symm.toEquiv.surjective a
  change markedExtendedBarDegreeRelativeNerveEquiv i F x e n
      ((actualExtendedDegree i F x n).obj.map k ((markedExtendedBarDegreeCoefficientIso i F x d n).inv ⟨b, w⟩)) =
    markedExtendedBarDegreeRelativeNerveEquiv i F x d n
      ((markedExtendedBarDegreeCoefficientIso i F x d n).inv ⟨b, w⟩) ⋙ markedBarRelativeDegreeMap i F x k
  rw [markedExtendedBarDegreeCoefficientIso_inv,
    ← (markedExtendedBarDegreeCoefficientInclusion i F x n b).hom.naturality_apply k,
    markedExtendedBarDegreeRelativeNerveEquiv_inclusion, markedExtendedBarDegreeRelativeNerveEquiv_inclusion,
    markedBarRelativeChainOfCoefficient_naturality, MarkedBarRelativeChain.toRelativeCategory_restrictDegree]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
