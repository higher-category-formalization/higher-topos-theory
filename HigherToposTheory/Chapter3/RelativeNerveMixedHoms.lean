module

public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import LeanFormalizations.Quasicategories.MixedPathQuotient

/-!
# Mixed Hom maps of a relative simplex

A mixed path lies in the thickening of the reversed indexing simplex with
one new last vertex, and runs from an indexing vertex to that apex.
Deleting the apex and taking the greatest remaining vertex gives the least
vertex in the original orientation, as in
[HTT Remark 3.2.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215).
The resulting map factors through the opposite of the initial segment at
the indexing vertex. This factor is what evaluates a relative simplex on
the actual mixed hom.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip pathMap)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

/-- The Hom from the original index `i`, read in reversed order, to the
new apex of the thickened ordinal. -/
abbrev MixedHom {n : ℕ} (i : Fin (n + 1)) :=
  (pt.{u} i.rev ⟶[SSet.{u}] tip n)

/-- The full-simplex weight, obtained by deleting the apex and taking the
greatest remaining vertex in the reversed order. -/
def mixedHomWeight {n : ℕ} (i : Fin (n + 1)) : MixedHom.{u} i ⟶ (Δ[n] : SSet.{u}).op :=
  MixedPathQuotient.toQuotient i.rev ≫ subdivisionQuotientProjection.app ⦋n⦌ ≫
    (stdSimplex.opIso ⦋n⦌).inv

theorem mixedHomWeight_eq_lastVertex {n : ℕ} (i : Fin (n + 1)) :
    mixedHomWeight.{u} i = MixedPathQuotient.chain i.rev ≫ subdivisionLastVertex.app ⦋n⦌ ≫
      (stdSimplex.opIso ⦋n⦌).inv := by
  rw [mixedHomWeight, MixedPathQuotient.toQuotient, Category.assoc,
    ← NatTrans.comp_app_assoc, subdivisionCollapseQuotientMap_projection]

/-- In the original orientation, the weight of a chain of mixed paths
records the reversed maxima, in reverse order. -/
theorem mixedHomWeight_vertex {n d : ℕ} (i : Fin (n + 1)) (p : (MixedHom.{u} i) _⦋d⦌)
    (j : Fin (d + 1)) :
    (opObjEquiv ((mixedHomWeight i).app (op ⦋d⦌) p)) j =
      (subdivisionMaximum n (MixedPathQuotient.pathPrefix
        ((p : ComposableArrows (SimplicialThickening.Path (pt.{u} i.rev).as (tip n).as) d).obj j.rev))).down.rev := by
  rw [mixedHomWeight_eq_lastVertex]
  change opObjEquiv (stdSimplex.opObjEquiv.{u,u}.symm ((subdivisionLastVertex.app ⦋n⦌).app
    (op ⦋d⦌) ((MixedPathQuotient.chain i.rev).app (op ⦋d⦌) p))) j = _
  rw [stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u,u}, subdivisionLastVertex_apply]
  rfl

/-- The opposite of the simplicial inclusion of an initial ordinal segment. -/
abbrev opPrefixInclusion {k n : ℕ} (h : k ≤ n) : (Δ[k] : SSet.{u}).op ⟶ (Δ[n] : SSet.{u}).op :=
  opFunctor.map (stdSimplex.map (prefixInclusion h))

private abbrev toFull {n : ℕ} (i : Fin (n + 1)) : (Δ[i.val] : SSet.{u}).op ⟶ (Δ[n] : SSet.{u}).op :=
  opPrefixInclusion (Nat.le_of_lt_succ i.isLt)

private abbrev oppositeVertex {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).op.obj d) (j : Fin (d.unop.len + 1)) : Fin (n + 1) :=
  (stdSimplex.objEquiv (opObjEquiv x)).toOrderHom j

private theorem opPrefixInclusion_apply {k n : ℕ} (h : k ≤ n) (d : SimplexCategoryᵒᵖ)
    (x : (Δ[k] : SSet.{u}).op.obj d) (j : Fin (d.unop.len + 1)) :
    oppositeVertex ((opPrefixInclusion h).app d x) j =
      (oppositeVertex x j).castLE (Nat.succ_le_succ h) := by
  simp only [oppositeVertex, opPrefixInclusion, opFunctor_map, Equiv.apply_symm_apply]
  rfl

private theorem opPrefixInclusion_injective {k n : ℕ} (h : k ≤ n) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((opPrefixInclusion.{u} h).app d) := by
  intro x y hx
  apply opObjEquiv.injective
  apply stdSimplex.ext
  intro j
  have h' := congrArg (fun z : (Δ[n] : SSet.{u}).op.obj d ↦ oppositeVertex z j) hx
  rw [opPrefixInclusion_apply, opPrefixInclusion_apply] at h'
  exact Fin.castLE_injective _ h'

private theorem mono_opPrefixInclusion {k n : ℕ} (h : k ≤ n) : Mono (opPrefixInclusion.{u} h) := by
  let : ∀ d, Mono ((opPrefixInclusion.{u} h).app d) := fun d ↦
    (mono_iff_injective _).2 (opPrefixInclusion_injective h d)
  exact NatTrans.mono_of_mono_app _

private theorem mixedHomWeight_bounded {n : ℕ} (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (p : (MixedHom.{u} i).obj d) (j : Fin (d.unop.len + 1)) :
    (oppositeVertex ((mixedHomWeight i).app d p) j).val ≤ i.val := by
  rcases d with ⟨⟨m⟩⟩
  change ((opObjEquiv ((mixedHomWeight i).app (op ⦋m⦌) p)) j).val ≤ i.val
  rw [mixedHomWeight_vertex]
  let c : ComposableArrows (SimplicialThickening.Path (pt.{u} i.rev).as (tip n).as) m := p
  let s := MixedPathQuotient.pathPrefix (c.obj j.rev)
  have h : (ULift.up i.rev : ULift.{u} (Fin (n + 1))) ≤ s.finset.max' s.nonempty :=
    Finset.le_max' _ _ ((MixedPathQuotient.mem_prefix (c.obj j.rev) i.rev).2 (c.obj j.rev).left)
  exact (Fin.rev_le_rev.mpr (show i.rev ≤ (s.finset.max' s.nonempty).down from h)).trans
    (le_of_eq (Fin.rev_rev i))

private def boundedPrefix {k n : ℕ} (d : SimplexCategoryᵒᵖ)
    (x : (Δ[n] : SSet.{u}).op.obj d) (h : ∀ j : Fin (d.unop.len + 1), (oppositeVertex x j).val ≤ k) :
    (Δ[k] : SSet.{u}).op.obj d :=
  opObjEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun := fun j ↦ ⟨(oppositeVertex x j).val, Nat.lt_succ_of_le (h j)⟩
      monotone' := fun _ _ hj ↦ (stdSimplex.objEquiv (opObjEquiv x)).toOrderHom.monotone hj }))

private theorem opPrefixInclusion_boundedPrefix {k n : ℕ} (h : k ≤ n) (d : SimplexCategoryᵒᵖ)
    (x : (Δ[n] : SSet.{u}).op.obj d) (hx) :
    (opPrefixInclusion h).app d (boundedPrefix d x hx) = x := by
  apply opObjEquiv.injective
  apply stdSimplex.ext
  intro j
  change oppositeVertex ((opPrefixInclusion h).app d (boundedPrefix d x hx)) j = oppositeVertex x j
  rw [opPrefixInclusion_apply]
  rfl

private def prefixApp {n : ℕ} (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (MixedHom.{u} i).obj d) : (Δ[i.val] : SSet.{u}).op.obj d :=
  boundedPrefix.{u} (k := i.val) (n := n) d ((mixedHomWeight i).app d x) (mixedHomWeight_bounded i d x)

private theorem prefixApp_spec {n : ℕ} (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (MixedHom.{u} i).obj d) :
    (toFull i).app d (prefixApp i d x) = (mixedHomWeight i).app d x :=
  opPrefixInclusion_boundedPrefix (Nat.le_of_lt_succ i.isLt) d ((mixedHomWeight i).app d x)
    (mixedHomWeight_bounded i d x)

private theorem naturality_of_degreewise_factor {X Y Z : SSet.{u}} (g : Y ⟶ Z) (p : X ⟶ Z)
    (f : ∀ d, X.obj d → Y.obj d) (hg : ∀ d, Function.Injective (g.app d))
    (w : ∀ d x, g.app d (f d x) = p.app d x) {d e : SimplexCategoryᵒᵖ}
    (a : d ⟶ e) (x : X.obj d) :
    f e (X.map a x) = Y.map a (f d x) := by
  apply hg e
  calc
    _ = p.app e (X.map a x) := w e _
    _ = Z.map a (p.app d x) := p.naturality_apply a x
    _ = Z.map a (g.app d (f d x)) := congrArg (fun z ↦ Z.map a z) (w d x).symm
    _ = _ := (g.naturality_apply a (f d x)).symm

/-- The mixed Hom weight lands in the opposite of the actual initial
segment ending at the original indexing vertex. -/
def mixedHomPrefix {n : ℕ} (i : Fin (n + 1)) : MixedHom.{u} i ⟶ (Δ[i.val] : SSet.{u}).op where
  app d := ↾prefixApp i d
  naturality _ _ a := ConcreteCategory.hom_ext _ _ (naturality_of_degreewise_factor
    (toFull i) (mixedHomWeight i) (prefixApp i) (opPrefixInclusion_injective _) (prefixApp_spec i) a)

/-- Forgetting the initial-segment bound recovers the full-simplex weight. -/
@[reassoc]
theorem mixedHomPrefix_toFull {n : ℕ} (i : Fin (n + 1)) :
    mixedHomPrefix.{u} i ≫ opPrefixInclusion (Nat.le_of_lt_succ i.isLt) = mixedHomWeight i := by
  ext d x
  exact prefixApp_spec i d x

private theorem opPrefix_comp {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) :
    opPrefixInclusion.{u} h ≫ opPrefixInclusion h' = opPrefixInclusion (h.trans h') := by
  have e : prefixInclusion h ≫ prefixInclusion h' = prefixInclusion (h.trans h') := by
    ext j : 3
    rfl
  change opFunctor.map (stdSimplex.map (prefixInclusion h)) ≫
    opFunctor.map (stdSimplex.map (prefixInclusion h')) = opFunctor.map (stdSimplex.map (prefixInclusion _))
  rw [← Functor.map_comp, ← Functor.map_comp, e]

private theorem prefixRestriction_toFull {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    opFunctor.map (stdSimplex.{u}.map (prefixRestriction a i)) ≫ toFull (a.toOrderHom i) =
      toFull i ≫ opFunctor.map (stdSimplex.{u}.map a) := by
  change opFunctor.map (stdSimplex.map (prefixRestriction a i)) ≫ opFunctor.map (stdSimplex.map (prefixInclusion _)) =
    opFunctor.map (stdSimplex.map (prefixInclusion _)) ≫ opFunctor.map (stdSimplex.map a)
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 2

private theorem orientStandard_map {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.{u}.map (SimplexCategory.rev.map a) ≫ (stdSimplex.opIso ⦋n⦌).inv =
      (stdSimplex.opIso ⦋m⦌).inv ≫ opFunctor.map (stdSimplex.{u}.map a) := by
  ext d x
  rcases d with ⟨⟨r⟩⟩
  apply opObjEquiv.injective
  apply stdSimplex.ext
  intro j
  let x : (Δ[m] : SSet.{u}) _⦋r⦌ := x
  let y : (Δ[n] : SSet.{u}) _⦋r⦌ := (stdSimplex.map (SimplexCategory.rev.map a)).app (op ⦋r⦌) x
  have h₁ : oppositeVertex (stdSimplex.opObjEquiv.{u}.symm y) j = (y j.rev).rev :=
    stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u,u} y j
  have h₂ : oppositeVertex (stdSimplex.opObjEquiv.{u}.symm x) j = (x j.rev).rev :=
    stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u,u} x j
  exact h₁.trans ((Fin.rev_rev _).trans (congrArg a.toOrderHom h₂).symm)

/-- Reindex a mixed path by the reversed ordinal operator, extending it
over the apex and transporting the old endpoint. -/
@[expose]
def mixedHomReindex {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    MixedHom.{u} i ⟶ MixedHom.{u} (a.toOrderHom i) :=
  pathMap (SimplexCategory.rev.map a) i.rev ≫
    eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
      (by simp [SimplexCategory.rev_map_apply]))

private abbrev rawWeight {n : ℕ} (j : Fin (n + 1)) : (pt.{u} j ⟶[SSet.{u}] tip n) ⟶ (Δ[n] : SSet.{u}).op :=
  MixedPathQuotient.toQuotient j ≫ subdivisionQuotientProjection.app ⦋n⦌ ≫
    (stdSimplex.opIso ⦋n⦌).inv

private theorem rawWeight_transport {n : ℕ} {j k : Fin (n + 1)} (h : j = k) :
    eqToHom (congrArg (fun q : Fin (n + 1) ↦ pt.{u} q ⟶[SSet.{u}] tip n) h) ≫ rawWeight k =
      rawWeight j := by
  subst k
  simp

/-- The full-simplex weight commutes with reindexing, including operators
that identify vertices. -/
@[reassoc]
theorem mixedHomWeight_naturality {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    mixedHomReindex.{u} a i ≫ mixedHomWeight (a.toOrderHom i) =
      mixedHomWeight i ≫ opFunctor.map (stdSimplex.map a) := by
  let b := SimplexCategory.rev.map a
  have he : b.toOrderHom i.rev = (a.toOrderHom i).rev := by simp [b]
  change (pathMap b i.rev ≫ eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n) he)) ≫
    rawWeight (a.toOrderHom i).rev = _
  calc
    _ = pathMap b i.rev ≫ rawWeight (b.toOrderHom i.rev) :=
      (Category.assoc _ _ _).trans (congrArg (pathMap b i.rev ≫ ·) (rawWeight_transport he))
    _ = (MixedPathQuotient.toQuotient i.rev ≫ subdivisionCollapseQuotient.map b) ≫
        subdivisionQuotientProjection.app ⦋n⦌ ≫ (stdSimplex.opIso ⦋n⦌).inv :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (MixedPathQuotient.toQuotient_naturality b i.rev))
    _ = mixedHomWeight i ≫ opFunctor.map (stdSimplex.map a) := by
      have hh := congrArg (fun f ↦ MixedPathQuotient.toQuotient i.rev ≫ f ≫ (stdSimplex.opIso.{u} ⦋n⦌).inv)
        (subdivisionQuotientProjection.{u}.naturality b)
      simp only [Category.assoc] at hh ⊢
      rw [orientStandard_map a] at hh
      exact hh

/-- The initial-segment weights commute with the actual maps of mixed Homs
and the restriction of the original simplex operator. -/
@[reassoc]
theorem mixedHomPrefix_naturality {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    mixedHomReindex.{u} a i ≫ mixedHomPrefix (a.toOrderHom i) =
      mixedHomPrefix i ≫ opFunctor.map (stdSimplex.map (prefixRestriction a i)) := by
  have : Mono (toFull.{u} (a.toOrderHom i)) := mono_opPrefixInclusion _
  apply (cancel_mono (toFull (a.toOrderHom i))).1
  calc
    _ = mixedHomReindex a i ≫ mixedHomWeight (a.toOrderHom i) :=
      (Category.assoc _ _ _).trans (congrArg (mixedHomReindex a i ≫ ·) (mixedHomPrefix_toFull (a.toOrderHom i)))
    _ = mixedHomWeight i ≫ opFunctor.map (stdSimplex.map a) := mixedHomWeight_naturality a i
    _ = _ := by
      rw [← mixedHomPrefix_toFull i, Category.assoc, ← prefixRestriction_toFull a i, ← Category.assoc]

/-- Before bounding the target, precomposition by a path in the old block
does not change the full-simplex weight of the mixed path. -/
@[reassoc]
theorem mixedHomWeight_precomp {n : ℕ} (i j : Fin (n + 1)) :
    eComp SSet.{u} (pt.{u} j.rev) (pt i.rev) (tip n) ≫ mixedHomWeight j =
      CartesianMonoidalCategory.snd _ _ ≫ mixedHomWeight i := by
  unfold mixedHomWeight
  exact MixedPathQuotient.precomp_map_assoc j.rev i.rev _

/-- Precomposing a mixed path in the old block includes its initial-segment
weight into the longer initial segment at the new starting vertex. -/
@[reassoc]
theorem mixedHomPrefix_precomp {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    eComp SSet.{u} (pt.{u} j.rev) (pt i.rev) (tip n) ≫ mixedHomPrefix j =
      CartesianMonoidalCategory.snd _ _ ≫ mixedHomPrefix i ≫ opPrefixInclusion (show i.val ≤ j.val from h) := by
  have : Mono (toFull.{u} j) := mono_opPrefixInclusion _
  apply (cancel_mono (toFull j)).1
  rw [Category.assoc, Category.assoc, Category.assoc, opPrefix_comp,
    mixedHomPrefix_toFull, mixedHomPrefix_toFull, mixedHomWeight_precomp]

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

/-- Evaluate the mixed Hom of the reversed simplex using its actual
initial-segment value in the original strict diagram. -/
@[expose]
def mixedHomEvaluation {n : ℕ} (x : Simplex F n) (i : Fin (n + 1)) :
    MixedHom.{u} i ⟶ (F.obj (x.base.obj i)).op :=
  mixedHomPrefix i ≫ opFunctor.map (x.value i)

/-- Evaluation is compatible with the action of the strict diagram along an
old edge. This is the mixed enriched composition law. -/
@[reassoc]
theorem mixedHomEvaluation_precomp {n : ℕ} (x : Simplex F n) {i j : Fin (n + 1)} (h : i ≤ j) :
    eComp SSet.{u} (pt.{u} j.rev) (pt i.rev) (tip n) ≫ mixedHomEvaluation x j =
      CartesianMonoidalCategory.snd _ _ ≫ mixedHomEvaluation x i ≫ opFunctor.map (F.map (x.base.map (homOfLE h))) := by
  unfold mixedHomEvaluation
  rw [mixedHomPrefix_precomp_assoc h, ← Functor.map_comp, Category.assoc, ← Functor.map_comp,
    x.compatible h]

/-- Evaluation of the actual restricted relative simplex agrees with
reindexing the mixed Hom and then evaluating the original simplex. -/
theorem mixedHomEvaluation_restrict {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (x : Simplex F n) (i : Fin (m + 1)) :
    mixedHomEvaluation (x.restrict a) i =
      mixedHomReindex a i ≫ mixedHomEvaluation x (a.toOrderHom i) := by
  change mixedHomPrefix i ≫ opFunctor.map
      (stdSimplex.map (prefixRestriction a i) ≫ x.value (a.toOrderHom i)) = _
  rw [Functor.map_comp, mixedHomEvaluation, ← mixedHomPrefix_naturality_assoc]

/-- A transformation of strict diagrams postcomposes each mixed Hom
evaluation with the component at its original indexing vertex. -/
@[reassoc]
theorem mixedHomEvaluation_map {G : C ⥤ SSet.{u}} (η : F ⟶ G)
    {n : ℕ} (x : Simplex F n) (i : Fin (n + 1)) :
    mixedHomEvaluation x i ≫ opFunctor.map (η.app (x.base.obj i)) =
      mixedHomEvaluation ((relativeNerveMap η).app (op ⦋n⦌) x) i := by
  change (mixedHomPrefix i ≫ opFunctor.map (x.value i)) ≫ opFunctor.map (η.app (x.base.obj i)) =
    mixedHomPrefix i ≫ opFunctor.map (x.value i ≫ η.app (x.base.obj i))
  rw [Functor.map_comp, Category.assoc]

/-- Changing the ordinary index category leaves the mixed Hom evaluation
unchanged. -/
theorem mixedHomEvaluation_reindex {D : Type u} [SmallCategory D] (Q : D ⥤ C)
    {n : ℕ} (x : Simplex (Q ⋙ F) n) (i : Fin (n + 1)) :
    mixedHomEvaluation ((relativeNerveReindex Q F).app (op ⦋n⦌) x) i = mixedHomEvaluation x i := by
  rfl

/-- At the last original vertex, the initial-segment bound imposes no
restriction on the usual mixed path weight. -/
theorem mixedHomPrefix_last (n : ℕ) :
    mixedHomPrefix.{u} (Fin.last n) = mixedHomWeight (Fin.last n) := by
  have h : prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
    ext j : 3
    rfl
  have w := mixedHomPrefix_toFull (Fin.last n : Fin (n + 1))
  change mixedHomPrefix (Fin.last n) ≫ opFunctor.map (stdSimplex.map (prefixInclusion (le_refl n))) =
    mixedHomWeight (Fin.last n) at w
  have h' : opFunctor.map (stdSimplex.{u}.map (prefixInclusion (le_refl n))) = 𝟙 _ :=
    (congrArg (fun f ↦ opFunctor.map (stdSimplex.{u}.map f)) h).trans
      ((congrArg opFunctor.map (stdSimplex.{u}.map_id ⦋n⦌)).trans (opFunctor.map_id _))
  exact ((congrArg (mixedHomPrefix (Fin.last n) ≫ ·) h').trans (Category.comp_id _)).symm.trans w

/-- At the last original vertex, the weight is the restriction of the
Book's actual collapsed-cone projection, followed by ordinal reversal. -/
theorem mixedHomPrefix_last_coherentWeight (n : ℕ) :
    mixedHomPrefix.{u} (Fin.last n) =
      RightMappingComparison.homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso n)
        (CoherentWeight.coneLeg_obj_pt coherentRealizationObjectsIso
          coherentRealizationStdSimplexIso (Fin.last n).rev)
        (CoherentWeight.coneLeg_obj_tip coherentRealizationObjectsIso coherentRealizationStdSimplexIso n) ≫
      (rightMappingCoherentWeightProjection coherentRealizationObjectsIso
        coherentRealizationStdSimplexIso coherentRightMapping_preserves).app ⦋n⦌ ≫ (stdSimplex.opIso ⦋n⦌).inv := by
  rw [mixedHomPrefix_last, mixedHomWeight_eq_lastVertex]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (stdSimplex.opIso.{u} ⦋n⦌).inv)
    (rightMappingCoherentWeightProjection_mixed coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves (Fin.last n).rev))).symm


end

end HigherToposTheory.RelativeNerve
