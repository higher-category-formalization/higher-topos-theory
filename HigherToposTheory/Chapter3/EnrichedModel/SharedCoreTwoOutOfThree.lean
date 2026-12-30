module

public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelTests
public import HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity

import all HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity
import all HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests

/-! # Common-rank recognition on composable pairs -/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w u

variable (D : Type u) [Category.{w} D]

/-- The comma category whose objects are a map and a second map out of its codomain. -/
abbrev ModelTestPairs := Comma (Arrow.rightFunc : Arrow D ⥤ D) (𝟭 D)

namespace ModelTestPairs

variable {D}

/-- The last vertex of a composable pair. -/
abbrev lastVertex : ModelTestPairs D ⥤ D :=
  Comma.snd Arrow.rightFunc (𝟭 D)

/-- The first edge of the composable pair. -/
abbrev firstEdge : ModelTestPairs D ⥤ Arrow D :=
  Comma.fst Arrow.rightFunc (𝟭 D)

/-- The second edge of the composable pair. -/
def secondEdge : ModelTestPairs D ⥤ Arrow D where
  obj p := CategoryTheory.Arrow.mk p.hom
  map m := Arrow.homMk m.left.right m.right m.w

/-- The composite edge of the composable pair. -/
def compositeEdge : ModelTestPairs D ⥤ Arrow D where
  obj p := CategoryTheory.Arrow.mk (p.left.hom ≫ p.hom)
  map {p q} m := Arrow.homMk m.left.left m.right (by
    have hw : m.left.right ≫ q.hom = p.hom ≫ m.right := m.w
    change m.left.left ≫ q.left.hom ≫ q.hom = (p.left.hom ≫ p.hom) ≫ m.right
    rw [← Category.assoc, Arrow.w m.left, Category.assoc, hw, Category.assoc])

/-- The two individual edges and their composite, in that order. -/
def edge : Fin 3 → ModelTestPairs D ⥤ Arrow D
  | 0 => firstEdge
  | 1 => secondEdge
  | 2 => compositeEdge

private theorem arrow_presentable_iff (ρ : Cardinal.{w}) [Fact ρ.IsRegular]
    [IsCardinalAccessibleCategory D ρ] (f : Arrow D) :
    IsCardinalPresentable f ρ ↔ IsCardinalPresentable f.left ρ ∧ IsCardinalPresentable f.right ρ := by
  change isCardinalPresentable (Comma (𝟭 D) (𝟭 D)) ρ f ↔ _
  rw [← Comma.isCardinalPresentable_eq (𝟭 D) (𝟭 D) ρ]
  rfl

private instance rightFunc_preservesPresentable (ρ : Cardinal.{w}) [Fact ρ.IsRegular]
    [IsCardinalAccessibleCategory D ρ] : (Arrow.rightFunc : Arrow D ⥤ D).PreservesCardinalPresentable ρ :=
  ⟨fun f hf ↦ ((arrow_presentable_iff ρ f).1 hf).2⟩

instance (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalAccessibleCategory D ρ] :
    IsCardinalAccessibleCategory (ModelTestPairs D) ρ :=
  inferInstanceAs (IsCardinalAccessibleCategory (Comma Arrow.rightFunc (𝟭 D)) ρ)

/-- A presentable pair has three presentable vertices at the same rank. -/
theorem vertices_presentable (ρ : Cardinal.{w}) [Fact ρ.IsRegular]
    [IsCardinalAccessibleCategory D ρ] {p : ModelTestPairs D} (hp : IsCardinalPresentable p ρ) :
    IsCardinalPresentable p.left.left ρ ∧
      IsCardinalPresentable p.left.right ρ ∧ IsCardinalPresentable p.right ρ := by
  change isCardinalPresentable (Comma Arrow.rightFunc (𝟭 D)) ρ p at hp
  rw [← Comma.isCardinalPresentable_eq Arrow.rightFunc (𝟭 D) ρ] at hp
  obtain ⟨hl, hr⟩ := hp
  obtain ⟨hx, hy⟩ := (arrow_presentable_iff ρ p.left).1 hl
  exact ⟨hx, hy, hr⟩

/-- Each of the three edge functors preserves presentability at the same rank. -/
theorem edge_preservesPresentable (ρ : Cardinal.{w}) [Fact ρ.IsRegular]
    [IsCardinalAccessibleCategory D ρ] (e : Fin 3) :
    (edge (D := D) e).PreservesCardinalPresentable ρ where
  le_inverseImage_isCardinalPresentable p hp := by
    obtain ⟨hx, hy, hz⟩ := vertices_presentable ρ hp
    fin_cases e
    · exact (arrow_presentable_iff ρ p.left).2 ⟨hx, hy⟩
    · exact (arrow_presentable_iff ρ (CategoryTheory.Arrow.mk p.hom)).2 ⟨hy, hz⟩
    · exact (arrow_presentable_iff ρ (CategoryTheory.Arrow.mk (p.left.hom ≫ p.hom))).2 ⟨hx, hz⟩

/-- Each of the three edge functors commutes with filtered colimits at the same rank. -/
theorem edge_accessible (ρ : Cardinal.{w}) [Fact ρ.IsRegular]
    [HasCardinalFilteredColimits D ρ] (e : Fin 3) :
    (edge (D := D) e).IsCardinalAccessible ρ := by
  let : (Arrow.rightFunc : Arrow D ⥤ D).IsCardinalAccessible ρ :=
    inferInstanceAs ((Comma.snd (𝟭 D) (𝟭 D)).IsCardinalAccessible ρ)
  let : HasCardinalFilteredColimits (Arrow D) ρ :=
    inferInstanceAs (HasCardinalFilteredColimits (Comma (𝟭 D) (𝟭 D)) ρ)
  let : (firstEdge (D := D)).IsCardinalAccessible ρ :=
    inferInstanceAs ((Comma.fst (Arrow.rightFunc : Arrow D ⥤ D) (𝟭 D)).IsCardinalAccessible ρ)
  let : (lastVertex (D := D)).IsCardinalAccessible ρ :=
    inferInstanceAs ((Comma.snd (Arrow.rightFunc : Arrow D ⥤ D) (𝟭 D)).IsCardinalAccessible ρ)
  fin_cases e
  · exact inferInstanceAs ((firstEdge (D := D)).IsCardinalAccessible ρ)
  · constructor
    intro J _ _
    have : HasColimitsOfShape J D := HasCardinalFilteredColimits.hasColimitsOfShape D ρ J
    let := (firstEdge (D := D)).preservesColimitsOfShape_of_isCardinalAccessible ρ J
    let := (lastVertex (D := D)).preservesColimitsOfShape_of_isCardinalAccessible ρ J
    refine ⟨fun {p} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves (firstEdge ⋙ Arrow.rightFunc) hc
    · exact isColimitOfPreserves lastVertex hc
  · constructor
    intro J _ _
    have : HasColimitsOfShape J D := HasCardinalFilteredColimits.hasColimitsOfShape D ρ J
    let := (firstEdge (D := D)).preservesColimitsOfShape_of_isCardinalAccessible ρ J
    let := (lastVertex (D := D)).preservesColimitsOfShape_of_isCardinalAccessible ρ J
    refine ⟨fun {p} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves (firstEdge ⋙ Arrow.leftFunc) hc
    · exact isColimitOfPreserves lastVertex hc

/-- A composable pair with two specified edges passing the surjectivity tests
has a single filtered presentation whose stages pass both sets of tests. -/
theorem simultaneous_surjectivity_presentation
    {ι : Type w} {ρ μ : Cardinal.{w}} [Fact ρ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory D ρ]
    (A B : ι → Arrow D ⥤ Type w) (α : ∀ i, A i ⟶ B i)
    [∀ i, (A i).IsCardinalAccessible ρ] [∀ i, (B i).IsCardinalAccessible ρ]
    (hsharp : ρ.SharplyLT μ) (hι : HasCardinalLT ι μ)
    (hB : ∀ {f : Arrow D}, IsCardinalPresentable f ρ → ∀ i, HasCardinalLT ((B i).obj f) μ)
    (j k : Fin 3) {p : ModelTestPairs D}
    (hj : ∀ i, Function.Surjective ((α i).app ((edge j).obj p)))
    (hk : ∀ i, Function.Surjective ((α i).app ((edge k).obj p))) :
    ∃ (L : Type w) (_ : PartialOrder L) (_ : IsCardinalFiltered L μ),
      (isCardinalPresentable (ModelTestPairs D) μ ⊓
        (fun q ↦ (∀ i, Function.Surjective ((α i).app ((edge j).obj q))) ∧
          ∀ i, Function.Surjective ((α i).app ((edge k).obj q)))).colimitsOfShape L p := by
  let index : Bool → Fin 3 := fun b ↦ if b then j else k
  let A' : Bool × ι → ModelTestPairs D ⥤ Type w := fun x ↦ edge (index x.1) ⋙ A x.2
  let B' : Bool × ι → ModelTestPairs D ⥤ Type w := fun x ↦ edge (index x.1) ⋙ B x.2
  let α' : ∀ x, A' x ⟶ B' x := fun x ↦ Functor.whiskerLeft (edge (index x.1)) (α x.2)
  let (e : Fin 3) := edge_accessible ρ (D := D) e
  let (x : Bool × ι) : (A' x).IsCardinalAccessible ρ := by dsimp only [A']; infer_instance
  let (x : Bool × ι) : (B' x).IsCardinalAccessible ρ := by dsimp only [B']; infer_instance
  have hsize : HasCardinalLT (Bool × ι) μ :=
    hasCardinalLT_prod (Fact.out : μ.IsRegular).aleph0_le
      (hasCardinalLT_of_finite Bool μ (Fact.out : μ.IsRegular).aleph0_le) hι
  have hb : ∀ {q : ModelTestPairs D}, IsCardinalPresentable q ρ →
      ∀ x, HasCardinalLT ((B' x).obj q) μ :=
    fun hq x ↦ hB ((edge_preservesPresentable ρ (index x.1)).le_inverseImage_isCardinalPresentable _ hq) x.2
  have hp : ∀ x, Function.Surjective ((α' x).app p) := by
    rintro ⟨b, i⟩
    cases b
    · exact hk i
    · exact hj i
  obtain ⟨L, _, _, ⟨q⟩⟩ := exists_small_surjectivity_presentation A' B' α' hsharp hsize hb hp
  exact ⟨L, inferInstance, inferInstance, ⟨q.ofLE (fun _ h ↦
    ⟨h.1, fun i ↦ h.2 (true, i), fun i ↦ h.2 (false, i)⟩)⟩⟩

/-- The single-arrow version of testing membership by a presentable presentation. -/
private theorem surjectivityClass_le_of_presentable
    {D₀ : Type u} [Category.{w} D₀] {ι : Type w} {ρ μ : Cardinal.{w}}
    [Fact ρ.IsRegular] [Fact μ.IsRegular] [IsCardinalAccessibleCategory D₀ ρ]
    (A B : ι → D₀ ⥤ Type w) (α : ∀ i, A i ⟶ B i)
    [∀ i, (A i).IsCardinalAccessible ρ] [∀ i, (B i).IsCardinalAccessible ρ]
    (hsharp : ρ.SharplyLT μ) (hι : HasCardinalLT ι μ)
    (hB : ∀ {f : D₀}, IsCardinalPresentable f ρ → ∀ i, HasCardinalLT ((B i).obj f) μ)
    (Q : ObjectProperty D₀)
    (hQ : ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J ρ],
      Q.IsClosedUnderColimitsOfShape J)
    (hsmall : ∀ f : D₀, IsCardinalPresentable f μ →
      (∀ i, Function.Surjective ((α i).app f)) → Q f) :
    (fun f ↦ ∀ i, Function.Surjective ((α i).app f)) ≤ Q := by
  intro f hf
  obtain ⟨J, _, _, ⟨p⟩⟩ := exists_small_surjectivity_presentation A B α hsharp hι hB hf
  let : IsCardinalFiltered J ρ := IsCardinalFiltered.of_le J hsharp.le
  let := hQ J
  exact Q.prop_of_isColimit p.isColimit (fun j ↦ hsmall _ (p.prop_diag_obj j).1 (p.prop_diag_obj j).2)

private theorem surjectivityClass_closed
    {D₀ : Type u} [Category.{w} D₀] {ι J : Type w} {ρ : Cardinal.{w}} [Fact ρ.IsRegular]
    [SmallCategory J] [IsCardinalFiltered J ρ]
    (A B : ι → D₀ ⥤ Type w) (α : ∀ i, A i ⟶ B i)
    [∀ i, (B i).IsCardinalAccessible ρ] :
    ObjectProperty.IsClosedUnderColimitsOfShape (fun f ↦ ∀ i, Function.Surjective ((α i).app f)) J := by
  refine ⟨fun f ⟨p⟩ ↦ surjective_of_isColimit_of_later_lifts A B α (ρ := ρ)
    p.isColimit (fun j i y ↦ ?_)⟩
  obtain ⟨x, hx⟩ := p.prop_diag_obj j i y
  exact ⟨j, 𝟙 _, x, hx.trans (by simp)⟩

/-- Surjectivity of all tests on a specified edge passes from a filtered diagram
of pairs to its colimit. -/
private theorem edge_surjective_of_isColimit {ι J : Type w} [SmallCategory J]
    {ρ : Cardinal.{w}} [Fact ρ.IsRegular] [IsCardinalFiltered J ρ]
    [HasCardinalFilteredColimits D ρ]
    (A B : ι → Arrow D ⥤ Type w) (α : ∀ i, A i ⟶ B i)
    [∀ i, (B i).IsCardinalAccessible ρ]
    (k : Fin 3) {P : J ⥤ ModelTestPairs D} {c : Cocone P}
    (hc : IsColimit c) (h : ∀ a i, Function.Surjective ((α i).app ((edge k).obj (P.obj a)))) :
    ∀ i, Function.Surjective ((α i).app ((edge k).obj c.pt)) := by
  intro i y
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J ρ
  let := ((B i).preservesColimitsOfShape_of_isCardinalAccessible ρ J)
  let : (edge (D := D) k).IsCardinalAccessible ρ := edge_accessible ρ k
  let := (edge (D := D) k).preservesColimitsOfShape_of_isCardinalAccessible ρ J
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (edge k ⋙ B i) hc) y
  obtain ⟨x, hx⟩ := h j i z
  refine ⟨(A i).map ((edge k).map (c.ι.app j)) x, ?_⟩
  calc
    _ = (B i).map ((edge k).map (c.ι.app j)) ((α i).app _ x) :=
      ConcreteCategory.congr_hom ((α i).naturality ((edge k).map (c.ι.app j))) x
    _ = (B i).map ((edge k).map (c.ι.app j)) z := by rw [hx]
    _ = y := hz

/-- Two-out-of-three on pairs presentable at the selected rank extends to
arbitrary composable pairs when membership is given by the accessible
surjectivity tests. Each implication uses one joint witness diagram. -/
theorem twoOutOfThree_of_presentablePairs
    {ι : Type w} {ρ μ : Cardinal.{w}} [Fact ρ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory D ρ]
    (A B : ι → Arrow D ⥤ Type w) (α : ∀ i, A i ⟶ B i)
    [∀ i, (A i).IsCardinalAccessible ρ] [∀ i, (B i).IsCardinalAccessible ρ]
    (hsharp : ρ.SharplyLT μ) (hι : HasCardinalLT ι μ)
    (hB : ∀ {f : Arrow D}, IsCardinalPresentable f ρ → ∀ i, HasCardinalLT ((B i).obj f) μ)
    (W : MorphismProperty D)
    (hW : ∀ f : Arrow D, W f.hom ↔ ∀ i, Function.Surjective ((α i).app f))
    (hsmall : ∀ p : ModelTestPairs D, IsCardinalPresentable p μ →
      (W p.left.hom → W p.hom → W (p.left.hom ≫ p.hom)) ∧
      (W p.hom → W (p.left.hom ≫ p.hom) → W p.left.hom) ∧
      (W p.left.hom → W (p.left.hom ≫ p.hom) → W p.hom)) :
    W.HasTwoOutOfThreeProperty := by
  have transfer (j k l : Fin 3)
      (hstage : ∀ p : ModelTestPairs D, IsCardinalPresentable p μ →
        W ((edge j).obj p).hom → W ((edge k).obj p).hom → W ((edge l).obj p).hom)
      (p : ModelTestPairs D) (hj : W ((edge j).obj p).hom) (hk : W ((edge k).obj p).hom) :
      W ((edge l).obj p).hom := by
    obtain ⟨L, _, _, ⟨q⟩⟩ := simultaneous_surjectivity_presentation A B α hsharp hι hB j k
      ((hW _).1 hj) ((hW _).1 hk)
    let : IsCardinalFiltered L ρ := IsCardinalFiltered.of_le L hsharp.le
    apply (hW _).2
    exact edge_surjective_of_isColimit (ρ := ρ) A B α l q.isColimit fun a ↦
      (hW _).1 (hstage _ (q.prop_diag_obj a).1
        ((hW _).2 (q.prop_diag_obj a).2.1) ((hW _).2 (q.prop_diag_obj a).2.2))
  refine {
    comp_mem := fun f g hf hg ↦ ?_
    of_postcomp := fun f g hg hfg ↦ ?_
    of_precomp := fun f g hf hfg ↦ ?_ }
  · exact transfer 0 1 2 (fun p hp ↦ (hsmall p hp).1) (Comma.mk (CategoryTheory.Arrow.mk f) _ g) hf hg
  · exact transfer 1 2 0 (fun p hp ↦ (hsmall p hp).2.1) (Comma.mk (CategoryTheory.Arrow.mk f) _ g) hg hfg
  · exact transfer 0 2 1 (fun p hp ↦ (hsmall p hp).2.2) (Comma.mk (CategoryTheory.Arrow.mk f) _ g) hf hfg

end ModelTestPairs

namespace SharedSmallCore

open HomotopicalAlgebra SmallObject

universe v u'

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  {F : C ⥤ D} (h : SharedSmallCore F)

/-- The candidate weak equivalences detected by the right factor of the
actual small object argument for the image of `J`. -/
def imageWeakEquivalences (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (I J : MorphismProperty C) (hJ : Small.{w} J.toSet)
    (hleft : ∀ a : J.toSet, IsCardinalPresentable a.1.left κ) : MorphismProperty D :=
  letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  letI := cardinalIterationOrderBot (Cardinal.lift.{v, w} κ)
  letI := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ J hJ hleft
  fun _ _ f ↦ (imageGenerators F I).rlp (πObj (imageGenerators F J) (Cardinal.lift.{v, w} κ) f)

private theorem imageWeakEquivalences_modelTests_and_presentation [ModelCategory C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C) :
    let W := h.imageWeakEquivalences κ hκ (G true) (G false) (hG false) (hleft false)
    (W.HasTwoOutOfThreeProperty ∧ (imageGenerators F (G false)).rlp.llp ≤ W ∧
      (imageGenerators F (G false)).rlp ⊓ W = (imageGenerators F (G true)).rlp) ∧
    ∀ f : Arrow D, W f.hom →
      ∃ (K : Type (max w v)) (_ : PartialOrder K) (_ : CategoryTheory.IsFiltered K),
        (show ObjectProperty (Arrow D) from fun a ↦ ∃ g : Arrow C, weakEquivalences C g.hom ∧
          Nonempty (F.mapArrow.obj g ≅ a)).colimitsOfShape K f := by
  let κ' := Cardinal.lift.{v, w} κ
  have : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := cardinalIterationOrderBot κ'
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  have : IsCardinalLocallyPresentable D κ' :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.lift_le.2 hκ)
  obtain ⟨μ, hμ, hsharp, hsize, hHom⟩ := h.exists_commonLiftedSmallObjectRank κ hκ G hG
  let μ' := Cardinal.lift.{v, w} μ
  have : Fact μ'.IsRegular := ⟨Cardinal.IsRegular.lift hμ.out⟩
  have hκμ : κ ≤ μ := Cardinal.lift_le.1 hsharp.le
  let G' := fun b ↦ imageGenerators F (G b)
  have hLeft' (b) : ∀ a : (G' b).toSet, IsCardinalPresentable a.1.left κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hleft b a
    exact h.isCardinalPresentable_obj κ hκ a.1.left
  have hRight' (b) : ∀ a : (G' b).toSet, IsCardinalPresentable a.1.right κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hright b a
    exact h.isCardinalPresentable_obj κ hκ a.1.right
  have hSmall' (b) : Small.{max w v} (G' b).toSet := (hsize b).small
  have : IsSmall.{max w v} (G' false) := ⟨hSmall' false⟩
  have : LocallySmall.{max w v} D := locallySmall_self D
  let := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ (G false) (hG false) (hleft false)
  let d := SmallObject.functorialFactorizationData (G' false) κ'
  let R := rightFactor d
  have : d.Z.IsCardinalAccessible κ' :=
    isCardinalAccessible_smallObject_Z (G' false) κ' (hLeft' false) (hRight' false)
  have : R.IsCardinalAccessible κ' := rightFactor_accessible d
  let e := equivShrink.{max w v} (G' true).toSet
  let idx (i : Shrink.{max w v} (G' true).toSet) := (e.symm i).1
  let A i := R ⋙ lifts (idx i)
  let B i := R ⋙ squares (idx i)
  let α i : A i ⟶ B i := Functor.whiskerLeft R (liftToSquare (idx i))
  let (i : Shrink.{max w v} (G' true).toSet) : (A i).IsCardinalAccessible κ' := by
    have := hRight' true (e.symm i)
    have := lifts_accessible (κ := κ') (idx i)
    dsimp only [A]
    infer_instance
  let (i : Shrink.{max w v} (G' true).toSet) : (B i).IsCardinalAccessible κ' := by
    have := hLeft' true (e.symm i)
    have := hRight' true (e.symm i)
    have := squares_accessible (κ := κ') (idx i)
    dsimp only [B]
    infer_instance
  let W := h.imageWeakEquivalences κ hκ (G true) (G false) (hG false) (hleft false)
  have hRlp (f : Arrow D) : W f.hom ↔ (G' true).rlp (R.obj f).hom := Iff.rfl
  have hW (f : Arrow D) : W f.hom ↔ ∀ i, Function.Surjective ((α i).app f) := by
    rw [hRlp]
    constructor
    · intro hf i
      exact (liftToSquare_surjective_iff (idx i) (R.obj f)).2 (hf _ (e.symm i).2)
    · intro hf X Y j hj
      let a : (G' true).toSet := ⟨CategoryTheory.Arrow.mk j, hj⟩
      have hLift := (liftToSquare_surjective_iff (idx (e a)) (R.obj f)).1 (hf (e a))
      change HasLiftingProperty (e.symm (e a)).1.hom _ at hLift
      rw [e.symm_apply_apply] at hLift
      exact hLift
  have : IsCardinalAccessibleCategory D μ' := hsharp.isCardinalAccessibleCategory D
  have hSquare (a f : Arrow D) (hL : IsCardinalPresentable a.left κ')
      (hR : IsCardinalPresentable a.right κ') (hf : IsCardinalPresentable f μ') :
      HasCardinalLT (a ⟶ f) μ' := by
    obtain ⟨hX, hY⟩ := (ModelTestPairs.arrow_presentable_iff μ' f).1 hf
    have hx : HasCardinalLT (a.left ⟶ f.left) μ' :=
      hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT hsharp (fun _ ↦ hHom _ _ inferInstance)
    have hy : HasCardinalLT (a.right ⟶ f.right) μ' :=
      hasCardinalLT_hom_of_isCardinalPresentable_of_sharplyLT hsharp (fun _ ↦ hHom _ _ inferInstance)
    exact (hasCardinalLT_prod (Fact.out : μ'.IsRegular).aleph0_le hx hy).of_injective
      (fun m : a ⟶ f ↦ (m.left, m.right))
      (fun m n hmn ↦ Arrow.hom_ext _ _ (congrArg Prod.fst hmn) (congrArg Prod.snd hmn))
  have hFactors (f : Arrow D) (hf : IsCardinalPresentable f μ') :
      IsCardinalPresentable (CategoryTheory.Arrow.mk (d.i.app f)) μ' ∧ IsCardinalPresentable (R.obj f) μ' := by
    obtain ⟨hX, hY⟩ := (ModelTestPairs.arrow_presentable_iff μ' f).1 hf
    exact isCardinalPresentable_smallObjectFactorArrows_of_sharplyLT hsharp
      (G' false) (hsize false) (hLeft' false) (hRight' false) hHom f.hom
  have hB : ∀ {f : Arrow D}, IsCardinalPresentable f κ' → ∀ i, HasCardinalLT ((B i).obj f) μ' := by
    intro f hf i
    exact hSquare (idx i) (R.obj f) (hLeft' true (e.symm i)) (hRight' true (e.symm i))
      (hFactors f (isCardinalPresentable_of_le _ hsharp.le)).2
  have : W.RespectsIso := MorphismProperty.RespectsIso.of_respects_arrow_iso W
    (fun f g iso hf ↦ (hRlp g).2 (((G' true).rlp.arrow_iso_iff (R.mapIso iso)).1 ((hRlp f).1 hf)))
  have hsource {X Y : C} (f : X ⟶ Y) : W (F.map f) ↔ weakEquivalences C f :=
    (h.weakEquivalences_iff_imageSmallObjectRight κ hκ (G true) (G false) hI hJ
      (hG false) (hleft false) f).symm
  have hindex : HasCardinalLT (Shrink.{max w v} (G' true).toSet) μ' :=
    (hasCardinalLT_iff_of_equiv e μ').1 (hsize true)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply ModelTestPairs.twoOutOfThree_of_presentablePairs A B α hsharp hindex hB W hW
    intro p hp
    have : IsCardinalAccessibleCategory D μ' := hsharp.isCardinalAccessibleCategory D
    obtain ⟨hX, hY, hZ⟩ := ModelTestPairs.vertices_presentable μ' hp
    obtain ⟨X, ⟨eX⟩⟩ := h.mem_essImage_of_isCardinalPresentable μ (hκ.trans hκμ) p.left.left
    obtain ⟨Y, ⟨eY⟩⟩ := h.mem_essImage_of_isCardinalPresentable μ (hκ.trans hκμ) p.left.right
    obtain ⟨Z, ⟨eZ⟩⟩ := h.mem_essImage_of_isCardinalPresentable μ (hκ.trans hκμ) p.right
    let ff := h.fullyFaithful
    let f := ff.preimage (eX.hom ≫ p.left.hom ≫ eY.inv)
    let g := ff.preimage (eY.hom ≫ p.hom ≫ eZ.inv)
    have hf : W p.left.hom ↔ weakEquivalences C f := by
      rw [← hsource f, ff.map_preimage, W.cancel_left_of_respectsIso, W.cancel_right_of_respectsIso]
    have hg : W p.hom ↔ weakEquivalences C g := by
      rw [← hsource g, ff.map_preimage, W.cancel_left_of_respectsIso, W.cancel_right_of_respectsIso]
    have hcomp : W (p.left.hom ≫ p.hom) ↔ weakEquivalences C (f ≫ g) := by
      rw [← hsource, F.map_comp, ff.map_preimage, ff.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [W.cancel_left_of_respectsIso eX.hom, ← Category.assoc p.left.hom p.hom eZ.inv,
        W.cancel_right_of_respectsIso (p.left.hom ≫ p.hom) eZ.inv]
    rw [hf, hg, hcomp]
    exact ⟨(weakEquivalences C).comp_mem f g, (weakEquivalences C).of_postcomp f g,
      (weakEquivalences C).of_precomp f g⟩
  · let L : Arrow D ⥤ Arrow D :=
      { obj f := CategoryTheory.Arrow.mk (d.i.app f)
        map m := Arrow.homMk m.left (d.Z.map m) (d.i.naturality m)
        map_id f := Arrow.hom_ext _ _ rfl (d.Z.map_id f)
        map_comp f g := Arrow.hom_ext _ _ rfl (d.Z.map_comp f g) }
    have hL (f : Arrow D) (hf : IsCardinalPresentable f μ') : W (L.obj f).hom := by
      have := (hFactors f hf).1
      obtain ⟨g, _, ⟨iso⟩⟩ := h.mem_essImage_mapArrow_of_isCardinalPresentable μ
        (hκ.trans hκμ) (L.obj f)
      have hAg : (G' false).rlp.llp (F.map g.hom) :=
        ((G' false).rlp.llp.arrow_iso_iff iso).2 (d.hi f)
      have hg := rlp_llp_of_imageGenerators_map h.fullyFaithful (G false) g.hom hAg
      rw [hJ, fibrations_llp] at hg
      exact (W.arrow_iso_iff iso).1 ((hsource g.hom).2 hg.2)
    have hLp (f : Arrow D) : W (L.obj f).hom := by
      obtain ⟨J, _, _, ⟨p⟩⟩ :=
        (isCardinalFilteredGenerator_isCardinalPresentable (Arrow D) μ').exists_colimitsOfShape f
      let : IsCardinalFiltered J κ' := IsCardinalFiltered.of_le J hsharp.le
      let := d.Z.preservesColimitsOfShape_of_isCardinalAccessible κ' J
      let : PreservesColimitsOfShape J L := by
        refine ⟨fun {P} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
        · change IsColimit ((Arrow.leftFunc : Arrow D ⥤ D).mapCocone c)
          exact isColimitOfPreserves (Arrow.leftFunc : Arrow D ⥤ D) hc
        · change IsColimit (d.Z.mapCocone c)
          exact isColimitOfPreserves d.Z hc
      apply (hW _).2
      exact surjective_of_isColimit_of_later_lifts A B α (ρ := κ')
        (isColimitOfPreserves L p.isColimit) (fun j i y ↦ by
          obtain ⟨x, hx⟩ := (hW _).1 (hL _ (p.prop_diag_obj j)) i y
          exact ⟨j, 𝟙 _, x, hx.trans (by simp)⟩)
    intro X Y f hf
    have sq : CommSq (d.i.app (CategoryTheory.Arrow.mk f)) f (d.p.app (CategoryTheory.Arrow.mk f)) (𝟙 Y) := ⟨by simp⟩
    have := hf _ (d.hp (CategoryTheory.Arrow.mk f))
    let retract : RetractArrow f (d.i.app (CategoryTheory.Arrow.mk f)) :=
      { i := Arrow.homMk (𝟙 _) sq.lift (by
          change 𝟙 X ≫ d.i.app (CategoryTheory.Arrow.mk f) = f ≫ sq.lift
          rw [Category.id_comp, sq.fac_left])
        r := Arrow.homMk (𝟙 _) (d.p.app (CategoryTheory.Arrow.mk f)) (by
          change 𝟙 X ≫ f = d.i.app (CategoryTheory.Arrow.mk f) ≫ d.p.app (CategoryTheory.Arrow.mk f)
          exact (Category.id_comp f).trans (d.fac_app (f := CategoryTheory.Arrow.mk f)).symm)
        retract := Arrow.hom_ext _ _ (Category.id_comp _) sq.fac_right }
    let p := CategoryTheory.Arrow.mk f
    have hret : RetractArrow (R.obj p).hom (R.obj (L.obj p)).hom := Retract.map retract R
    exact (hRlp p).2 (MorphismProperty.of_retract hret ((hRlp (L.obj p)).1 (hLp p)))
  · let Idx b := Shrink.{max w v} (G' b).toSet
    let equivIdx b := equivShrink.{max w v} (G' b).toSet
    let a (b) (i : Idx b) := ((equivIdx b).symm i).1
    let U b (i : Idx b) := lifts (a b i)
    let V b (i : Idx b) := squares (a b i)
    let δ b (i : Idx b) : U b i ⟶ V b i := liftToSquare (a b i)
    let (b : Bool) (i : Idx b) : (U b i).IsCardinalAccessible κ' := by
      have := hRight' b ((equivIdx b).symm i)
      exact lifts_accessible (κ := κ') (a b i)
    let (b : Bool) (i : Idx b) : (V b i).IsCardinalAccessible κ' := by
      have := hLeft' b ((equivIdx b).symm i)
      have := hRight' b ((equivIdx b).symm i)
      exact squares_accessible (κ := κ') (a b i)
    have direct (b : Bool) (f : Arrow D) :
        (G' b).rlp f.hom ↔ ∀ i, Function.Surjective ((δ b i).app f) := by
      constructor
      · intro hf i
        exact (liftToSquare_surjective_iff (a b i) f).2 (hf _ ((equivIdx b).symm i).2)
      · intro hf X Y j hj
        let g : (G' b).toSet := ⟨CategoryTheory.Arrow.mk j, hj⟩
        have hLift := (liftToSquare_surjective_iff (a b (equivIdx b g)) f).1
          (hf (equivIdx b g))
        change HasLiftingProperty ((equivIdx b).symm (equivIdx b g)).1.hom _ at hLift
        rw [(equivIdx b).symm_apply_apply] at hLift
        exact hLift
    have hIndex (b) : HasCardinalLT (Idx b) μ' :=
      (hasCardinalLT_iff_of_equiv (equivIdx b) μ').1 (hsize b)
    have hDirect (b) {f : Arrow D} (hf : IsCardinalPresentable f κ') (i : Idx b) :
        HasCardinalLT ((V b i).obj f) μ' :=
      hSquare (a b i) f (hLeft' b ((equivIdx b).symm i)) (hRight' b ((equivIdx b).symm i))
        (isCardinalPresentable_of_le _ hsharp.le)
    let U' : Idx false ⊕ Idx true → Arrow D ⥤ Type (max w v)
      | .inl i => U false i
      | .inr i => A i
    let V' : Idx false ⊕ Idx true → Arrow D ⥤ Type (max w v)
      | .inl i => V false i
      | .inr i => B i
    let δ' : ∀ i, U' i ⟶ V' i
      | .inl i => δ false i
      | .inr i => α i
    let (i : Idx false ⊕ Idx true) : (U' i).IsCardinalAccessible κ' := by
      cases i <;> dsimp only [U'] <;> infer_instance
    let (i : Idx false ⊕ Idx true) : (V' i).IsCardinalAccessible κ' := by
      cases i <;> dsimp only [V'] <;> infer_instance
    let P : ObjectProperty (Arrow D) := fun f ↦ (G' false).rlp f.hom ∧ W f.hom
    let Q : ObjectProperty (Arrow D) := fun f ↦ (G' true).rlp f.hom
    have hP (f : Arrow D) : P f ↔ ∀ i, Function.Surjective ((δ' i).app f) := by
      constructor
      · rintro ⟨hf, hw⟩ (i | i)
        · exact (direct false f).1 hf i
        · exact (hW f).1 hw i
      · intro h
        exact ⟨(direct false f).2 (fun i ↦ h (.inl i)), (hW f).2 (fun i ↦ h (.inr i))⟩
    have hPclosed (J : Type (max w v)) [SmallCategory J] [IsCardinalFiltered J κ'] :
        P.IsClosedUnderColimitsOfShape J := by
      have heq : P = (fun f ↦ ∀ i, Function.Surjective ((δ' i).app f)) :=
        funext (fun f ↦ propext (hP f))
      rw [heq]
      exact ModelTestPairs.surjectivityClass_closed (ρ := κ') U' V' δ'
    have hQclosed (J : Type (max w v)) [SmallCategory J] [IsCardinalFiltered J κ'] :
        Q.IsClosedUnderColimitsOfShape J := by
      have heq : Q = (fun f ↦ ∀ i, Function.Surjective ((δ true i).app f)) :=
        funext (fun f ↦ propext (direct true f))
      rw [heq]
      exact ModelTestPairs.surjectivityClass_closed (ρ := κ') (U true) (V true) (δ true)
    have hcompact (f : Arrow D) (hf : IsCardinalPresentable f μ') : P f ↔ Q f := by
      obtain ⟨g, _, ⟨iso⟩⟩ := h.mem_essImage_mapArrow_of_isCardinalPresentable μ (hκ.trans hκμ) f
      change (G' false).rlp f.hom ∧ W f.hom ↔ (G' true).rlp f.hom
      rw [← (G' false).rlp.arrow_iso_iff iso, ← W.arrow_iso_iff iso,
        ← (G' true).rlp.arrow_iso_iff iso]
      change (G' false).rlp (F.map g.hom) ∧ W (F.map g.hom) ↔ (G' true).rlp (F.map g.hom)
      rw [imageGenerators_rlp_map_iff h.fullyFaithful, imageGenerators_rlp_map_iff h.fullyFaithful,
        hsource, hI, hJ]
      rfl
    have hPQ : P ≤ Q := by
      have hBoth : HasCardinalLT (Idx false ⊕ Idx true) μ' :=
        (hasCardinalLT_sum_iff _ _ _ (Fact.out : μ'.IsRegular).aleph0_le).2 ⟨hIndex false, hIndex true⟩
      have hBound {f : Arrow D} (hf : IsCardinalPresentable f κ') :
          ∀ i, HasCardinalLT ((V' i).obj f) μ' :=
        fun | .inl i => hDirect false hf i | .inr i => hB hf i
      exact fun f hf ↦ ModelTestPairs.surjectivityClass_le_of_presentable U' V' δ'
        hsharp hBoth hBound Q hQclosed (fun g hg ht ↦ (hcompact g hg).1 ((hP g).2 ht))
        f ((hP f).1 hf)
    have hQP : Q ≤ P := fun f hf ↦
      ModelTestPairs.surjectivityClass_le_of_presentable (U true) (V true) (δ true)
        hsharp (hIndex true) (fun hf ↦ hDirect true hf) P hPclosed
        (fun g hg ht ↦ (hcompact g hg).2 ((direct true g).2 ht)) f ((direct true f).1 hf)
    exact le_antisymm (fun _ _ f hf ↦ hPQ (CategoryTheory.Arrow.mk f) hf)
      (fun _ _ f hf ↦ hQP (CategoryTheory.Arrow.mk f) hf)
  · intro f hf
    obtain ⟨K, hK, hKμ, ⟨p⟩⟩ :=
      exists_small_surjectivity_presentation A B α hsharp hindex hB ((hW f).1 hf)
    refine ⟨K, hK, isFiltered_of_isCardinalFiltered K μ', ⟨p.ofLE ?_⟩⟩
    intro a ha
    have : IsCardinalPresentable a μ' := ha.1
    obtain ⟨g, _, ⟨iso⟩⟩ :=
      h.mem_essImage_mapArrow_of_isCardinalPresentable μ (hκ.trans hκμ) a
    exact ⟨g, (hsource g.hom).1 ((W.arrow_iso_iff iso).2 ((hW a).2 ha.2)), ⟨iso⟩⟩

/-- The actual image factorization tests satisfy the three model-recognition
conditions. The two types of generators are indexed by `true` for cofibrations
and `false` for trivial cofibrations. -/
theorem imageWeakEquivalences_modelTests [ModelCategory C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C) :
    let W := h.imageWeakEquivalences κ hκ (G true) (G false) (hG false) (hleft false)
    W.HasTwoOutOfThreeProperty ∧ (imageGenerators F (G false)).rlp.llp ≤ W ∧
      (imageGenerators F (G false)).rlp ⊓ W = (imageGenerators F (G true)).rlp :=
  (h.imageWeakEquivalences_modelTests_and_presentation κ hκ G hG hleft hright hI hJ).1

/-- Each weak arrow in the image-factorization model is an actual filtered
colimit of arrows isomorphic to images of original weak equivalences. -/
theorem imageWeakEquivalences_filteredPresentation [ModelCategory C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)
    {f : Arrow D}
    (hf : h.imageWeakEquivalences κ hκ (G true) (G false) (hG false) (hleft false) f.hom) :
    ∃ (K : Type (max w v)) (_ : PartialOrder K) (_ : CategoryTheory.IsFiltered K),
      (show ObjectProperty (Arrow D) from fun a ↦ ∃ g : Arrow C, weakEquivalences C g.hom ∧
        Nonempty (F.mapArrow.obj g ≅ a)).colimitsOfShape K f :=
  (h.imageWeakEquivalences_modelTests_and_presentation κ hκ G hG hleft hright hI hJ).2 f hf

/-- Global two-out-of-three for the actual enlarged weak-equivalence test. -/
theorem imageWeakEquivalences_twoOutOfThree [ModelCategory C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C) :
    (h.imageWeakEquivalences κ hκ (G true) (G false) (hG false) (hleft false)).HasTwoOutOfThreeProperty :=
  (h.imageWeakEquivalences_modelTests κ hκ G hG hleft hright hI hJ).1

end SharedSmallCore

end HigherToposTheory.EnrichedModel
