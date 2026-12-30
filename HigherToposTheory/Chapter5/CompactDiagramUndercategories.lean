module

public import HigherToposTheory.Chapter5.CompactLeftFibrationProducts
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactObjectsInTowers
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Compactness of undercategories of small diagrams of compact objects

[HTT Corollary 5.3.4.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(April 2017, printed p. 401): let `κ` be a regular cardinal, let `C` be an
∞-category admitting small `κ`-filtered colimits, and let `p : K ⟶ C` be a
`κ`-small diagram such that `p(x)` is a `κ`-compact object of `C` for every
vertex `x` of `K`. Then the left fibration `C_{p/} ⟶ C` is `κ`-compact.

## Proof outline

The contravariant functor `simplicialUndercategoryOverFunctor C : (Over C)ᵒᵖ ⥤ Over C`
sends every small colimit of diagrams over `C` to a strict limit in `Over C`, because
joining on the right with a test simplicial set `W` preserves all small colimits into
`Under W` (`simplicialJoinUnderRight_preservesColimitsOfShape`).

We argue directly on the skeletal cell decomposition `SSet.relativeCellComplex K` of `K`:
1. For any standard simplex `Δ[n]`, the inclusion of the final vertex `n` is right anodyne
   (`rightAnodyneExtensions_stdSimplex_lastVertex`), so restriction `C_{p/} ⟶ C_{p(n)/}` is a
   trivial Kan fibration over `C` (`trivialKanFibrations_simplicialUndercategoryRestrict`),
   hence a covariant equivalence to a `κ`-compact left fibration (Lemma 5.3.4.8(1)).
2. By induction on `n`, every `κ`-small simplicial set `K` of dimension `< n` satisfies the
   conclusion: `n = 0` gives the identity left fibration `C ⟶ C`, and the cell attachment
   pushout for `n + 1` writes `C_{p/}` as a pullback along a left fibration of `κ`-small
   products of already-compact left fibrations, closed by `IsKappaCompactLeftFibration.pi`
   and `IsKappaCompactLeftFibration.of_isPullback`.
3. If `κ = ℵ₀`, every `κ`-small simplicial set is finite and hence finite-dimensional.
   If `ℵ₀ < κ`, `K` is the sequential colimit of its skeleta, expressing `C_{p/}` as the
   strict inverse limit of a tower of `κ`-compact left fibrations with left-fibration
   transitions, closed by `isKappaCompactLeftFibration_limit_of_tower`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Colimit-to-limit property of simplicial undercategories in `Over C` -/

def simplicialUndercategoryOverHomEquiv {K C : SSet.{u}} (p : K ⟶ C) (P : Over C) :
    (P ⟶ Over.mk (simplicialUndercategoryProjection p)) ≃
      { a : simplicialJoin K P.left ⟶ C //
        simplicialJoinInl K P.left ≫ a = p ∧ simplicialJoinInr K P.left ≫ a = P.hom } where
  toFun f := ⟨(simplicialUndercategoryHomEquiv p P.left f.left).val,
    (simplicialUndercategoryHomEquiv p P.left f.left).property, by
      rw [← simplicialUndercategoryProjection_homEquiv]; exact Over.w f⟩
  invFun a := Over.homMk ((simplicialUndercategoryHomEquiv p P.left).symm ⟨a.val, a.property.1⟩)
    (by
      simp only [Over.mk_hom]
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact a.property.2)
  left_inv f := by
    apply Over.OverMorphism.ext
    exact Equiv.symm_apply_apply _ _
  right_inv a := by
    apply Subtype.ext
    change ((simplicialUndercategoryHomEquiv p P.left)
      ((simplicialUndercategoryHomEquiv p P.left).symm ⟨a.val, a.property.1⟩)).val = a.val
    rw [Equiv.apply_symm_apply]

def simplicialUndercategoryOverRestrict {K L C : SSet.{u}} (p : K ⟶ C) {q : L ⟶ C}
    (k : L ⟶ K) (h : k ≫ p = q) :
    Over.mk (simplicialUndercategoryProjection p) ⟶ Over.mk (simplicialUndercategoryProjection q) :=
  Over.homMk (simplicialUndercategoryChange p k (𝟙 C) (by rw [Category.comp_id, h]))
    (by simp only [Over.mk_hom]; rw [simplicialUndercategoryChange_projection, Category.comp_id])

theorem simplicialUndercategoryOverHomEquiv_restrict {K L C : SSet.{u}} (p : K ⟶ C)
    {q : L ⟶ C} (k : L ⟶ K) (h : k ≫ p = q) {P : Over C}
    (z : P ⟶ Over.mk (simplicialUndercategoryProjection p)) :
    (simplicialUndercategoryOverHomEquiv q P
        (z ≫ simplicialUndercategoryOverRestrict p k h)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 P.left) ≫
        (simplicialUndercategoryOverHomEquiv p P z).val := by
  change (simplicialUndercategoryHomEquiv q P.left
    (z.left ≫ simplicialUndercategoryChange p k (𝟙 C) (by rw [Category.comp_id, h]))).val = _
  rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

theorem simplicialUndercategoryChange_id_self {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialUndercategoryChange p (𝟙 K) (𝟙 C) (r := p) (by simp) =
      𝟙 (simplicialUndercategory p) := by
  let W := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv p W).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_change p (𝟙 K) (𝟙 C) (r := p) (by simp) (𝟙 W)
  rw [Category.id_comp] at h
  refine h.trans ?_
  rw [show (𝟙 K ×ₘ 𝟙 W) = 𝟙 (K, W) from rfl,
    CategoryTheory.Functor.map_id simplicialJoinBifunctor (K, W),
    Category.id_comp, Category.comp_id]

theorem simplicialUndercategoryChange_comp_self {K L M C : SSet.{u}}
    {p : K ⟶ C} {q : L ⟶ C} {r : M ⟶ C}
    (f : M ⟶ L) (g : L ⟶ K) (hf : f ≫ q = r) (hg : g ≫ p = q) :
    simplicialUndercategoryChange p g (𝟙 C) (r := q) (by rw [Category.comp_id, hg]) ≫
      simplicialUndercategoryChange q f (𝟙 C) (r := r) (by rw [Category.comp_id, hf]) =
      simplicialUndercategoryChange p (f ≫ g) (𝟙 C) (r := r)
        (by rw [Category.comp_id, Category.assoc, hg, hf]) := by
  let W := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv r W).injective
  apply Subtype.ext
  have h₁ := simplicialUndercategoryHomEquiv_change q f (𝟙 C) (r := r)
    (by rw [Category.comp_id, hf])
    (simplicialUndercategoryChange p g (𝟙 C) (r := q) (by rw [Category.comp_id, hg]))
  have h₂ := simplicialUndercategoryHomEquiv_change p g (𝟙 C) (r := q)
    (by rw [Category.comp_id, hg]) (𝟙 W)
  have h₃ := simplicialUndercategoryHomEquiv_change p (f ≫ g) (𝟙 C) (r := r)
    (by rw [Category.comp_id, Category.assoc, hg, hf]) (𝟙 W)
  rw [Category.id_comp] at h₂ h₃
  rw [h₁, h₂, h₃, Category.comp_id, Category.comp_id, ← Category.assoc,
    ← Functor.map_comp, prod_comp, Category.comp_id]

/-- Restriction defines a contravariant functor from diagrams over `C` to their simplicial
undercategories over `C`. -/
def simplicialUndercategoryOverFunctor (C : SSet.{u}) : (Over C)ᵒᵖ ⥤ Over C where
  obj d := Over.mk (simplicialUndercategoryProjection d.unop.hom)
  map f := simplicialUndercategoryOverRestrict _ f.unop.left (Over.w f.unop)
  map_id d := by
    apply Over.OverMorphism.ext
    exact simplicialUndercategoryChange_id_self d.unop.hom
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact (simplicialUndercategoryChange_comp_self g.unop.left f.unop.left
      (Over.w g.unop) (Over.w f.unop)).symm

/-- The undercategory functor turns any small colimit of diagrams over `C` into a strict limit
in `Over C`. -/
def isLimit_simplicialUndercategoryOverFunctor_of_isColimit
    {J : Type v} [Category.{w} J] [Small.{u} J] {C : SSet.{u}} {F : J ⥤ Over C} {c : Cocone F}
    (hc : IsColimit c) :
    IsLimit ((simplicialUndercategoryOverFunctor C).mapCone c.op) := by
  apply IsLimit.ofExistsUnique
  intro z
  let W := z.pt.left
  let E := F ⋙ Over.forget C
  let R := LeanFormalizations.Quasicategories.simplicialJoinUnderRight W
  let : PreservesColimitsOfShape J R :=
    LeanFormalizations.Quasicategories.simplicialJoinUnderRight_preservesColimitsOfShape W J
  let hE := isColimitOfPreserves (Over.forget C) hc
  let hR := isColimitOfPreserves R hE
  let probes (j : J) : z.pt ⟶ Over.mk (simplicialUndercategoryProjection (F.obj j).hom) :=
    z.π.app (op j)
  let maps (j : J) := simplicialUndercategoryOverHomEquiv (F.obj j).hom z.pt (probes j)
  let D : Cocone (E ⋙ R) :=
    { pt := Under.mk z.pt.hom
      ι :=
        { app := fun j ↦ Under.homMk (maps j).val (maps j).property.2
          naturality := fun i j f ↦ by
            apply Under.UnderMorphism.ext
            change simplicialJoinBifunctor.map ((F.map f).left ×ₘ 𝟙 W) ≫ (maps j).val =
              (maps i).val ≫ 𝟙 C
            rw [Category.comp_id]
            have hz : probes j ≫
                simplicialUndercategoryOverRestrict (F.obj j).hom (F.map f).left
                  (Over.w (F.map f)) = probes i := z.w f.op
            exact (simplicialUndercategoryOverHomEquiv_restrict (F.obj j).hom (F.map f).left
              (Over.w (F.map f)) (probes j)).symm.trans
                (congrArg (fun g ↦ (simplicialUndercategoryOverHomEquiv (F.obj i).hom z.pt g).val)
                  hz) } }
  let cj (j : J) : F.obj j ⟶ c.pt := c.ι.app j
  let l : R.obj c.pt.left ⟶ Under.mk z.pt.hom := hR.desc D
  have hl (j : J) : simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ l.right = (maps j).val :=
    congrArg Under.Hom.right (hR.fac D j)
  have hleft : simplicialJoinInl c.pt.left W ≫ l.right = c.pt.hom := by
    apply hE.hom_ext
    intro j
    change (cj j).left ≫ (simplicialJoinInl c.pt.left W ≫ l.right) = (cj j).left ≫ c.pt.hom
    have hnat : simplicialJoinInl (F.obj j).left W ≫
        simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) =
        (cj j).left ≫ simplicialJoinInl c.pt.left W :=
      simplicialJoinInl_naturality (cj j).left (𝟙 W)
    calc (cj j).left ≫ (simplicialJoinInl c.pt.left W ≫ l.right)
        = (simplicialJoinInl (F.obj j).left W ≫
            simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W)) ≫ l.right := by
          rw [hnat]; exact (Category.assoc _ _ _).symm
      _ = simplicialJoinInl (F.obj j).left W ≫ (maps j).val := by
          rw [← hl j]; exact Category.assoc _ _ _
      _ = (F.obj j).hom := (maps j).property.1
      _ = (cj j).left ≫ c.pt.hom := (Over.w (cj j)).symm
  let lift : z.pt ⟶ Over.mk (simplicialUndercategoryProjection c.pt.hom) :=
    (simplicialUndercategoryOverHomEquiv c.pt.hom z.pt).symm ⟨l.right, hleft, Under.w l⟩
  have hlift : (simplicialUndercategoryOverHomEquiv c.pt.hom z.pt lift).val = l.right :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have fac (j : J) :
      lift ≫ simplicialUndercategoryOverRestrict c.pt.hom (cj j).left (Over.w (cj j)) =
        probes j := by
    apply (simplicialUndercategoryOverHomEquiv (F.obj j).hom z.pt).injective
    apply Subtype.ext
    exact (simplicialUndercategoryOverHomEquiv_restrict c.pt.hom (cj j).left (Over.w (cj j))
      lift).trans ((congrArg (simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ ·) hlift).trans
        (hl j))
  refine ⟨lift, fun j ↦ fac j.unop, fun v' hv' ↦ ?_⟩
  apply (simplicialUndercategoryOverHomEquiv c.pt.hom z.pt).injective
  apply Subtype.ext
  rw [hlift]
  let a := simplicialUndercategoryOverHomEquiv c.pt.hom z.pt v'
  let b : R.obj c.pt.left ⟶ Under.mk z.pt.hom := Under.homMk a.val a.property.2
  have ef : b = l := by
    apply hR.hom_ext
    intro j
    apply Under.UnderMorphism.ext
    change simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ a.val =
      simplicialJoinBifunctor.map ((cj j).left ×ₘ 𝟙 W) ≫ l.right
    have hz : v' ≫ simplicialUndercategoryOverRestrict c.pt.hom (cj j).left (Over.w (cj j)) =
        probes j := hv' (op j)
    exact ((simplicialUndercategoryOverHomEquiv_restrict c.pt.hom (cj j).left (Over.w (cj j))
      v').symm.trans (congrArg (fun g ↦
        (simplicialUndercategoryOverHomEquiv (F.obj j).hom z.pt g).val) hz)).trans (hl j).symm
  exact congrArg Under.Hom.right ef

/-- The undercategory functor, viewed covariantly into `(Over C)ᵒᵖ`, preserves small colimits. -/
theorem preservesColimitsOfShape_simplicialUndercategoryOverFunctor_rightOp (C : SSet.{u})
    (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesColimitsOfShape J (simplicialUndercategoryOverFunctor C).rightOp where
  preservesColimit {_} := ⟨fun {_} hc ↦
    ⟨isColimitCoconeRightOpOfCone _ (isLimit_simplicialUndercategoryOverFunctor_of_isColimit hc)⟩⟩

/-! ### Base cases and skeletal induction -/

private theorem trivialKanFibrations_overRestrict {A B C : SSet.{u}} [C.Quasicategory]
    (p : B ⟶ C) {q : A ⟶ C} (k : A ⟶ B) (hk : IsRightAnodyne k) (h : k ≫ p = q) :
    trivialKanFibrations (simplicialUndercategoryOverRestrict p k h).left := by
  subst h
  exact trivialKanFibrations_simplicialUndercategoryRestrict k hk p

private theorem leftFibrations_overRestrict {A B C : SSet.{u}} [C.Quasicategory]
    (p : B ⟶ C) {q : A ⟶ C} (k : A ⟶ B) [Mono k] (h : k ≫ p = q) :
    leftFibrations (simplicialUndercategoryOverRestrict p k h).left := by
  subst h
  exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryRestrict k p)

private theorem isKappaCompactLeftFibration_of_iso {C : SSet.{u}} {κ : Cardinal.{v}}
    {P Q : Over C} (e : P ≅ Q) (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) :
    IsKappaCompactLeftFibration.{u, v, w} κ Q := by
  have hQl : leftFibrations Q.hom := by
    have hw : e.inv.left ≫ P.hom = Q.hom := e.inv.w
    rw [← hw]
    exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso e.inv.left) hP.2.1
  exact ((LeftFibrationCovariantZigzag.of_iso e hQl).isKappaCompactLeftFibration_iff
    hP.2.1 hQl).1 hP

private theorem isKappaCompactLeftFibration_of_iso_domain {E K C : SSet.{u}}
    {κ : Cardinal.{v}} (e : E ≅ K) (p : K ⟶ C)
    (h : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (e.hom ≫ p)))) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let U := simplicialUndercategoryOverFunctor C
  let eO : Over.mk (e.hom ≫ p) ≅ Over.mk p := Over.isoMk e rfl
  exact isKappaCompactLeftFibration_of_iso (P := U.obj (op (Over.mk (e.hom ≫ p))))
    (Q := U.obj (op (Over.mk p))) (U.mapIso eO.op).symm h

/-- For any diagram `p : Δ[n] ⟶ C` whose last vertex is `κ`-compact, the undercategory
`C_{p/} ⟶ C` is a `κ`-compact left fibration. -/
private theorem isKappaCompactLeftFibration_stdSimplex {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (n : ℕ) (p : (Δ[n] : SSet.{u}) ⟶ C)
    (hp : IsKappaCompactObject.{u, v, w} κ
      (p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last n)))) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let : C.Quasicategory := hC.quasicategory
  let lastV : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last n)
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const lastV
  let q : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (p.app (op ⦋0⦌) lastV)
  have hi : IsRightAnodyne i :=
    (isRightAnodyne_iff_rightAnodyneExtensions i).2 (rightAnodyneExtensions_stdSimplex_lastVertex n)
  have hcomp : i ≫ p = q := SSet.const_comp lastV p
  let r : Over.mk (simplicialUndercategoryProjection p) ⟶
      Over.mk (simplicialUndercategoryProjection q) :=
    simplicialUndercategoryOverRestrict p i hcomp
  have hrTriv : trivialKanFibrations r.left := trivialKanFibrations_overRestrict p i hi hcomp
  have hrCov : covariantHEquivalences C r :=
    covariantHEquivalences_of_rlp_monomorphisms r (trivialKanFibrations_eq_rlp_monomorphisms ▸ hrTriv)
  have hPl : leftFibrations (simplicialUndercategoryProjection p) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p)
  have hQl : leftFibrations (simplicialUndercategoryProjection q) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hQ : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection q)) :=
    (isKappaCompactObject_iff_isKappaCompactLeftFibration _).1 hp
  have hz : LeftFibrationCovariantZigzag (Over.mk (simplicialUndercategoryProjection p))
      (Over.mk (simplicialUndercategoryProjection q)) :=
    Relation.EqvGen.rel _ _ ⟨hPl, hQl, r, hrCov⟩
  exact (hz.isKappaCompactLeftFibration_iff hPl hQl).2 hQ

/-- A `κ`-small coproduct of diagrams whose undercategories are `κ`-compact has a `κ`-compact
undercategory. -/
private theorem isKappaCompactLeftFibration_sigma {I : Type u} {K : I → SSet.{u}}
    {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hI : HasCardinalLT I κ)
    (p : (∐ K) ⟶ C)
    (hK : ∀ i, IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (Sigma.ι K i ≫ p)))) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let F : Discrete I ⥤ Over C := Discrete.functor fun i ↦ Over.mk (Sigma.ι K i ≫ p)
  let c : Cocone F :=
    { pt := Over.mk p
      ι := Discrete.natTrans fun i ↦ Over.homMk (Sigma.ι K i.as) rfl }
  have hc : IsColimit c := by
    apply isColimitOfReflects (Over.forget C)
    let α : Discrete.functor K ≅ F ⋙ Over.forget C := Discrete.natIso fun _ ↦ Iso.refl _
    exact (IsColimit.equivOfNatIsoOfIso α _ _
      (Cocone.ext (Iso.refl _) fun ⟨i⟩ ↦ by simp [α, F])) (coproductIsCoproduct K)
  have hlim := isLimit_simplicialUndercategoryOverFunctor_of_isColimit hc
  let U := simplicialUndercategoryOverFunctor C
  let P : I → Over C := fun i ↦ Over.mk (simplicialUndercategoryProjection (Sigma.ι K i ≫ p))
  let e₁ : Over.mk (simplicialUndercategoryProjection p) ≅ limit (F.op ⋙ U) :=
    hlim.conePointUniqueUpToIso (limit.isLimit _)
  let e₂ : ∏ᶜ P ≅ limit (F.op ⋙ U) :=
    HasLimit.isoOfEquivalence (Discrete.opposite I).symm (Discrete.natIso fun _ ↦ Iso.refl _)
  exact isKappaCompactLeftFibration_of_iso (e₂ ≪≫ e₁.symm)
    (IsKappaCompactLeftFibration.pi hC hI P hK)

/-- A pushout of diagrams along a monomorphism whose three corners have `κ`-compact
undercategories has a `κ`-compact undercategory. -/
private theorem isKappaCompactLeftFibration_pushout {A B D E C : SSet.{u}} {κ : Cardinal.{v}}
    {t : A ⟶ B} {l : A ⟶ D} [Mono l] {r : B ⟶ E} {b : D ⟶ E}
    (hpo : IsPushout t l r b) (p : E ⟶ C)
    (hA : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (t ≫ r ≫ p))))
    (hB : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (r ≫ p))))
    (hD : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (b ≫ p)))) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let : C.Quasicategory := hA.1.quasicategory
  have hw : l ≫ b ≫ p = t ≫ r ≫ p := by rw [← Category.assoc, ← hpo.w, Category.assoc]
  let f₀ : Over.mk (t ≫ r ≫ p) ⟶ Over.mk (r ≫ p) := Over.homMk t rfl
  let g₀ : Over.mk (t ≫ r ≫ p) ⟶ Over.mk (b ≫ p) := Over.homMk l hw
  let r₀ : Over.mk (r ≫ p) ⟶ Over.mk p := Over.homMk r rfl
  let b₀ : Over.mk (b ≫ p) ⟶ Over.mk p := Over.homMk b rfl
  have hpoOver : IsPushout f₀ g₀ r₀ b₀ :=
    IsPushout.of_map (F := Over.forget C) (Over.OverMorphism.ext hpo.w) hpo
  let U := simplicialUndercategoryOverFunctor C
  let : PreservesColimitsOfShape WalkingSpan U.rightOp :=
    preservesColimitsOfShape_simplicialUndercategoryOverFunctor_rightOp C WalkingSpan
  have hpb : IsPullback (U.map b₀.op) (U.map r₀.op) (U.map g₀.op) (U.map f₀.op) :=
    (U.rightOp.map_isPushout hpoOver).unop
  have hlLeft : leftFibrations (U.map g₀.op).left := leftFibrations_overRestrict (b ≫ p) l hw
  have hpbC : IsKappaCompactLeftFibration.{u, v, w} κ (pullback (U.map g₀.op) (U.map f₀.op)) :=
    IsKappaCompactLeftFibration.of_isPullback (IsPullback.of_hasPullback _ _) hlLeft hD hB hA
  exact isKappaCompactLeftFibration_of_iso hpb.isoPullback.symm hpbC

private theorem hasDimensionLT_skeletonOfMono_bot (K : SSet.{u}) (n : ℕ) :
    HasDimensionLT (SSet.skeletonOfMono (Subcomplex.ι ⊥ : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K) n : SSet.{u}) n := by
  constructor
  intro d hd
  ext ⟨x, hx⟩
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  by_contra hnd
  have hnd' : x ∈ K.nonDegenerate d :=
    (SSet.nonDegenerate_iff_of_mono (Subcomplex.ι _) ⟨x, hx⟩).2 hnd
  have hmem := (SSet.mem_skeletonOfMono_obj_iff_of_nonDegenerate
    (Subcomplex.ι ⊥ : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K) ⟨x, hnd'⟩ n).1 hx
  rcases hmem with hbot | hlt
  · simp at hbot
  · omega

private theorem hasCardinalLT_cell {K : SSet.{u}} {κ : Cardinal.{v}} (hK : IsKappaSmall K κ)
    (n : ℕ) :
    HasCardinalLT (SSet.relativeCellComplexOfMono.Cell
      (Subcomplex.ι ⊥ : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K) n) κ := by
  let f : SSet.relativeCellComplexOfMono.Cell
      (Subcomplex.ι ⊥ : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K) n → K.N :=
    fun c ↦ SSet.N.mk c.simplex c.nonDegenerate
  refine HasCardinalLT.of_injective hK f ?_
  intro c₁ c₂ h
  ext
  have hs : SSet.S.mk c₁.simplex = SSet.S.mk c₂.simplex := congrArg SSet.N.toS h
  exact (SSet.S.ext_iff _ _).1 hs

/-- Skeletal induction: every `κ`-small simplicial set of dimension `< n` satisfies
HTT Corollary 5.3.4.14. -/
private theorem isKappaCompactLeftFibration_of_hasDimensionLT {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (n : ℕ) :
    ∀ {K : SSet.{u}}, K.HasDimensionLT n → IsKappaSmall K κ → ∀ (p : K ⟶ C),
      (∀ x : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) x)) →
      IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  induction n with
  | zero =>
    intro K hdim _ p _
    have hinit : IsInitial K :=
      SSet.isInitialOfNotNonempty ((SSet.notNonempty_iff_hasDimensionLT_zero K).2 hdim)
    have : IsIso (simplicialUndercategoryProjection p) :=
      isIso_simplicialUndercategoryProjection_of_isInitial hinit p
    let e : Over.mk (simplicialUndercategoryProjection p) ≅ Over.mk (𝟙 C) :=
      Over.isoMk (asIso (simplicialUndercategoryProjection p)) (by simp)
    exact isKappaCompactLeftFibration_of_iso e.symm (IsKappaCompactLeftFibration.id hC)
  | succ n ih =>
    intro K hdim hK p hp
    let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := Subcomplex.ι ⊥
    have htop : SSet.skeletonOfMono i (n + 1) = ⊤ := by
      rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ (n + 1)]
      intro m hm
      simp [SSet.skeletonOfMono_obj_eq_top i hm]
    let eTop : (SSet.skeletonOfMono i (n + 1) : SSet.{u}) ≅ K :=
      Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso K
    have heTop : eTop.hom = (SSet.skeletonOfMono i (n + 1)).ι := by
      ext d ⟨x, hx⟩
      rfl
    let pTop : (SSet.skeletonOfMono i (n + 1) : SSet.{u}) ⟶ C := eTop.hom ≫ p
    have hpo := SSet.relativeCellComplexOfMono.isPushout i n
    have hCellLT : HasCardinalLT (SSet.relativeCellComplexOfMono.Cell i n) κ :=
      hasCardinalLT_cell hK n
    have hB : IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection
          (SSet.relativeCellComplexOfMono.r i n ≫ pTop))) := by
      have hsmall : IsKappaSmall (SSet.skeletonOfMono i n : SSet.{u}) κ := hK.subcomplex _
      refine ih (hasDimensionLT_skeletonOfMono_bot K n) hsmall _ fun x ↦ ?_
      have hinc : (SSet.relativeCellComplexOfMono.r i n ≫ pTop).app (op ⦋0⦌) x =
          p.app (op ⦋0⦌) ((SSet.skeletonOfMono i n).ι.app (op ⦋0⦌) x) := by
        change p.app (op ⦋0⦌) ((SSet.relativeCellComplexOfMono.r i n ≫ eTop.hom).app (op ⦋0⦌) x) = _
        rw [heTop]
        rfl
      rw [hinc]
      exact hp _
    have hD : IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection
          (SSet.relativeCellComplexOfMono.b i n ≫ pTop))) := by
      refine isKappaCompactLeftFibration_sigma hC hCellLT _ fun c ↦ ?_
      refine isKappaCompactLeftFibration_stdSimplex hC n _ ?_
      have hval : (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦ (Δ[n] : SSet.{u})) c ≫
          SSet.relativeCellComplexOfMono.b i n ≫ pTop).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (Fin.last n)) =
          p.app (op ⦋0⦌) (c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last n))) := by
        have hcb : c.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b i n ≫ eTop.hom = c.map := by
          rw [heTop]
          exact c.ι_b_ι
        change p.app (op ⦋0⦌) ((c.ιSigmaStdSimplex ≫
          SSet.relativeCellComplexOfMono.b i n ≫ eTop.hom).app (op ⦋0⦌) _) = _
        rw [hcb]
      rw [hval]
      exact hp _
    have hA : IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection
          (SSet.relativeCellComplexOfMono.t i n ≫
            SSet.relativeCellComplexOfMono.r i n ≫ pTop))) := by
      refine isKappaCompactLeftFibration_sigma hC hCellLT _ fun c ↦ ?_
      have hbdSmall : IsKappaSmall (boundary.{u} n : SSet.{u}) κ := by
        have hfin : IsKappaSmall (boundary.{u} n : SSet.{u}) Cardinal.aleph0.{v} :=
          (isKappaSmall_aleph0_iff _).2 inferInstance
        exact hfin.of_le hC.isRegular.aleph0_le
      refine ih inferInstance hbdSmall _ fun x ↦ ?_
      have hval : (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
          (boundary.{u} n : SSet.{u})) c ≫
          SSet.relativeCellComplexOfMono.t i n ≫
          SSet.relativeCellComplexOfMono.r i n ≫ pTop).app (op ⦋0⦌) x =
          p.app (op ⦋0⦌) (((boundary n).ι ≫ c.map).app (op ⦋0⦌) x) := by
        have hct : c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i n ≫
            SSet.relativeCellComplexOfMono.r i n ≫ eTop.hom = (boundary n).ι ≫ c.map := by
          rw [heTop]
          change c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i n ≫
            (SSet.skeletonOfMono i n).ι = _
          rw [c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
        change p.app (op ⦋0⦌) ((c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i n ≫
          SSet.relativeCellComplexOfMono.r i n ≫ eTop.hom).app (op ⦋0⦌) x) = _
        rw [hct]
      rw [hval]
      exact hp _
    have hMonoL : Mono (SSet.relativeCellComplexOfMono.l i n) := by
      infer_instance
    have hTopC : IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection pTop)) :=
      isKappaCompactLeftFibration_pushout hpo pTop hA hB hD
    exact isKappaCompactLeftFibration_of_iso_domain eTop p hTopC

/-! ### Main theorem: HTT Corollary 5.3.4.14 -/

/-- **HTT Corollary 5.3.4.14.** Let `κ` be a regular cardinal and let `C` be an ∞-category
admitting small `κ`-filtered colimits. If `p : K ⟶ C` is a `κ`-small diagram whose value at
every vertex of `K` is a `κ`-compact object of `C`, then the left fibration `C_{p/} ⟶ C` is
`κ`-compact. -/
theorem isKappaCompactLeftFibration_simplicialUndercategoryProjection
    {C K : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    (hK : IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) x)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let : C.Quasicategory := hC.quasicategory
  rcases eq_or_lt_of_le hC.isRegular.aleph0_le with hκ₀ | hκUnc
  · have hfin : K.Finite := (isKappaSmall_aleph0_iff K).1 (hκ₀ ▸ hK)
    obtain ⟨n, hn⟩ := SSet.hasDimensionLT_of_finite (X := K)
    exact isKappaCompactLeftFibration_of_hasDimensionLT hC n hn hK p hp
  · let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := Subcomplex.ι ⊥
    let cells := SSet.relativeCellComplex K
    let D : ℕ ⥤ Over C :=
      { obj := fun n ↦ Over.mk ((SSet.skeletonOfMono i n).ι ≫ p)
        map := fun f ↦ Over.homMk (Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone
          (leOfHom f))) rfl
        map_id := fun _ ↦ Over.OverMorphism.ext rfl
        map_comp := fun _ _ ↦ Over.OverMorphism.ext rfl }
    let c : Cocone D :=
      { pt := Over.mk p
        ι :=
          { app := fun n ↦ Over.homMk (SSet.skeletonOfMono i n).ι rfl
            naturality := fun _ _ _ ↦ Over.OverMorphism.ext rfl } }
    have hc : IsColimit c := by
      apply isColimitOfReflects (Over.forget C)
      exact IsColimit.ofIsoColimit cells.isColimit (Cocone.ext (Iso.refl _) fun n ↦ by
        simp [c, cells]; rfl)
    let U := simplicialUndercategoryOverFunctor C
    let T : ℕᵒᵖ ⥤ Over C := D.op ⋙ U
    have hlim : IsLimit (U.mapCone c.op) :=
      isLimit_simplicialUndercategoryOverFunctor_of_isColimit hc
    let e : Over.mk (simplicialUndercategoryProjection p) ≅ limit T :=
      hlim.conePointUniqueUpToIso (limit.isLimit T)
    have hTobj (n : ℕ) : IsKappaCompactLeftFibration.{u, v, w} κ (T.obj (op n)) := by
      refine isKappaCompactLeftFibration_of_hasDimensionLT hC n
        (hasDimensionLT_skeletonOfMono_bot K n) (hK.subcomplex _) _ fun x ↦ ?_
      exact hp ((SSet.skeletonOfMono i n).ι.app (op ⦋0⦌) x)
    have hTstep (n : ℕ) :
        leftFibrations (T.map (homOfLE (Nat.le_add_right n 1)).op).left :=
      (isLeftFibration_iff_leftFibrations _).1
        (isLeftFibration_simplicialUndercategoryRestrict
          (Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.le_add_right n 1)))
          ((SSet.skeletonOfMono i (n + 1)).ι ≫ p))
    exact isKappaCompactLeftFibration_of_iso e.symm
      (isKappaCompactLeftFibration_limit_of_tower hκUnc T (hTobj 0).2.1 hTstep hTobj)

/-- Equivalent fat-undercategory formulation of HTT Corollary 5.3.4.14: under the same
hypotheses, the left fibration `C^{p/} ⟶ C` is `κ`-compact. -/
theorem isKappaCompactLeftFibration_fatUndercategoryProjection
    {C K : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    (hK : IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) x)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (fatUndercategoryProjection p)) := by
  let : C.Quasicategory := hC.quasicategory
  have hU := isKappaCompactLeftFibration_simplicialUndercategoryProjection hC hK p hp
  have hUl : leftFibrations (simplicialUndercategoryProjection p) := hU.2.1
  have hFl : leftFibrations (fatUndercategoryProjection p) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)
  let comp : Over.mk (simplicialUndercategoryProjection p) ⟶
      Over.mk (fatUndercategoryProjection p) :=
    Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p)
  have hCov : covariantHEquivalences C comp := by
    apply (covariantHEquivalences_iff_geometric_vertexFibres comp hUl hFl).2
    intro z
    have h : ((Over.pullback z).map comp).left = fatUndercategoryFiberComparison p z := by
      apply pullback.hom_ext <;> simp [comp]
    rw [h]
    let := kanComplex_simplicialUndercategoryFiber p z
    let := kanComplex_fatUndercategoryFiber p z
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p z)
  have hz : LeftFibrationCovariantZigzag (Over.mk (simplicialUndercategoryProjection p))
      (Over.mk (fatUndercategoryProjection p)) :=
    Relation.EqvGen.rel _ _ ⟨hUl, hFl, comp, hCov⟩
  exact (hz.isKappaCompactLeftFibration_iff hUl hFl).1 hU

end

end HigherToposTheory
