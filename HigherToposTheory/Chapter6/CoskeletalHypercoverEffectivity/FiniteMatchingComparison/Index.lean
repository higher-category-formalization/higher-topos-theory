module

public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import HigherToposTheory.Chapter1.FullSubcategory
import all LeanFormalizations.Quasicategories.NerveJoin

/-!
# Face attachment in the truncated semisimplex slice

The opposite nerve of the actual truncated slice over `[m]` is built by
adding one injective face of degree `k+1` at a time. The new subdiagram is
the slice of faces factoring through that face. Its intersection with the
old subdiagram consists of the proper faces.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

open SemiSimplexCoskeletal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Degree of the domain of an original face. -/
abbrev degree {n m : ℕ} (a : SemiSlice n m) := a.left.obj.len

theorem degree_le_of_hom {n m : ℕ} {a b : SemiSlice n m} (f : a ⟶ b) : degree a ≤ degree b :=
  SimplexCategory.len_le_of_mono (SemiSimplexCategory.toSimplexCategory.map f.left.hom)

theorem eq_of_hom_of_degree_eq {n m : ℕ} {a b : SemiSlice n m} (f : a ⟶ b)
    (h : degree a = degree b) : a = b := by
  obtain ⟨⟨⟨i⟩, hi⟩, a, rfl⟩ := CostructuredArrow.mk_surjective a
  obtain ⟨⟨⟨j⟩, hj⟩, b, rfl⟩ := CostructuredArrow.mk_surjective b
  change i = j at h
  subst j
  let g : ⦋i⦌ₛ ⟶ ⦋i⦌ₛ := f.left.hom
  have hg : g = 𝟙 _ := by
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    rw [SemiSimplexCategory.toSimplexCategory.map_id]
    exact SimplexCategory.eq_id_of_mono (SemiSimplexCategory.toSimplexCategory.map g)
  have hw : g ≫ b = a := CostructuredArrow.w f
  rw [hg, Category.id_comp] at hw
  subst a
  rfl

/-- One of the original top-degree injective faces, with its actual slice object. -/
abbrev TopFace (k m : ℕ) := {a : SemiSlice (k + 1) m // degree a = k + 1}

def topFace {k m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) : TopFace k m :=
  let a : SemiTruncated (k + 1) := ⟨⦋k + 1⦌ₛ, le_rfl⟩
  ⟨CostructuredArrow.mk (S := semiTruncatedInclusion (k + 1)) (Y := a) f, rfl⟩

theorem topFace_injective (k m : ℕ) :
    Function.Injective (topFace (k := k) (m := m)) := by
  intro f g h
  let code (a : TopFace k m) :=
    (⟨a.val.left, a.val.hom⟩ :
      Σ x : SemiTruncated (k + 1), (semiTruncatedInclusion (k + 1)).obj x ⟶ ⦋m⦌ₛ)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (congrArg code h)).2

theorem topFace_surjective (k m : ℕ) :
    Function.Surjective (topFace (k := k) (m := m)) := by
  rintro ⟨a, ha⟩
  obtain ⟨⟨⟨i⟩, hi⟩, f, rfl⟩ := CostructuredArrow.mk_surjective a
  change i = k + 1 at ha
  subst i
  exact ⟨f, rfl⟩

instance (k m : ℕ) : Finite (TopFace k m) := by
  let e : (⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) ≃ (Fin (k + 1 + 1) ↪o Fin (m + 1)) :=
    SemiSimplexCategory.homEquiv
  let : Finite (⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :=
    Finite.of_injective (fun f ↦ (e f : Fin (k + 1 + 1) → Fin (m + 1)))
      (fun f g h ↦ e.injective (DFunLike.ext _ _ (congrFun h)))
  exact Finite.of_equiv _ (Equiv.ofBijective topFace ⟨topFace_injective k m, topFace_surjective k m⟩)

/-- The ambient opposite nerve is the one used in the mounted right-slice test. -/
abbrev SliceShape (k m : ℕ) : SSet.{u} :=
  nerve (rightSlice.{u} (semiTruncatedInclusion (k + 1)) ⦋m⦌ₛ)

private abbrev ordinaryFace {k m : ℕ}
    (x : rightSlice.{u} (semiTruncatedInclusion (k + 1)) ⦋m⦌ₛ) : SemiSlice (k + 1) m :=
  AsSmall.down.obj x.unop

private def selectedFaces {k m : ℕ} (P : SemiSlice (k + 1) m → Prop) :
    (SliceShape.{u} k m).Subcomplex :=
  fullSubcategory _ (fun x ↦ P (ordinaryFace (nerveEquiv (SSet.HomotopyCategory.objEquiv x))))

private theorem mem_selectedFaces {k m d : ℕ} (P : SemiSlice (k + 1) m → Prop)
    (x : (SliceShape.{u} k m) _⦋d⦌) :
    x ∈ (selectedFaces P).obj (op ⦋d⦌) ↔ ∀ i : Fin (d + 1), P (ordinaryFace (x.obj i)) := by
  constructor
  · intro h i
    exact h (SimplexCategory.const ⦋0⦌ ⦋d⦌ i)
  · intro h a
    exact h (a.toOrderHom 0)

open Classical in
/-- A stage contains all lower faces and the selected top-degree faces. -/
def stage {k m : ℕ} (s : Finset (TopFace k m)) : (SliceShape.{u} k m).Subcomplex :=
  selectedFaces (fun a ↦ degree a ≤ k ∨ ∃ f ∈ s, f.val = a)

/-- The closed face in the original slice consists of maps factoring through it. -/
def closedFace {k m : ℕ} (f : TopFace k m) : (SliceShape.{u} k m).Subcomplex :=
  selectedFaces (fun a ↦ Nonempty (a ⟶ f.val))

/-- The boundary consists of the strict lower-degree faces of the chosen face. -/
def faceBoundary {k m : ℕ} (f : TopFace k m) : (SliceShape.{u} k m).Subcomplex :=
  selectedFaces (fun a ↦ degree a ≤ k ∧ Nonempty (a ⟶ f.val))

open Classical in
/-- Adding the chosen face only attaches its original lower-degree boundary. -/
theorem faceAttachment_inf {k m : ℕ} {s : Finset (TopFace k m)}
    {f : TopFace k m} (hf : f ∉ s) : stage.{u} s ⊓ closedFace f = faceBoundary f := by
  ext ⟨⟨d⟩⟩ x
  change (_ ∧ _) ↔ _
  rw [stage, closedFace, faceBoundary, mem_selectedFaces, mem_selectedFaces, mem_selectedFaces]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    refine ⟨?_, h₂ i⟩
    rcases h₁ i with h | ⟨g, hg, he⟩
    · exact h
    · obtain ⟨a⟩ := h₂ i
      have hf' : g.val = f.val := eq_of_hom_of_degree_eq (eqToHom he ≫ a) (g.property.trans f.property.symm)
      exact (hf (Subtype.ext hf' ▸ hg)).elim
  · intro h
    exact ⟨fun i ↦ Or.inl (h i).1, fun i ↦ (h i).2⟩

open Classical in
/-- Every simplex involving the newly added face lies in the same closed face.
The first vertex of the opposite chain already has that degree. -/
theorem faceAttachment_sup {k m : ℕ} (s : Finset (TopFace k m))
    (f : TopFace k m) : stage.{u} s ⊔ closedFace f = stage (insert f s) := by
  ext ⟨⟨d⟩⟩ x
  change (_ ∨ _) ↔ _
  rw [stage, closedFace, stage, mem_selectedFaces, mem_selectedFaces, mem_selectedFaces]
  constructor
  · rintro (h | h) i
    · rcases h i with hi | ⟨g, hg, he⟩
      · exact Or.inl hi
      · exact Or.inr ⟨g, Finset.mem_insert_of_mem hg, he⟩
    · obtain ⟨a⟩ := h i
      have hDeg := degree_le_of_hom a
      rw [f.property] at hDeg
      by_cases hi : degree (ordinaryFace (x.obj i)) ≤ k
      · exact Or.inl hi
      · have he : degree (ordinaryFace (x.obj i)) = degree f.val := by rw [f.property]; omega
        exact Or.inr ⟨f, Finset.mem_insert_self .., (eq_of_hom_of_degree_eq a he).symm⟩
  · intro h
    by_cases hOld : ∀ i, degree (ordinaryFace (x.obj i)) ≤ k ∨
        ∃ g ∈ s, g.val = ordinaryFace (x.obj i)
    · exact Or.inl hOld
    · push Not at hOld
      obtain ⟨i, hi, hNot⟩ := hOld
      obtain ⟨g, hg, he⟩ := (h i).resolve_left (Nat.not_le_of_lt hi)
      have hg' : g = f := (Finset.mem_insert.1 hg).resolve_right (fun hs ↦ hNot g hs he)
      subst g
      have a : f.val ⟶ ordinaryFace (x.obj 0) :=
        eqToHom he ≫ AsSmall.down.map (x.map' 0 i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)).unop
      have he₀ : f.val = ordinaryFace (x.obj 0) := eq_of_hom_of_degree_eq a (by
        have hLower := degree_le_of_hom a
        have hUpper := (ordinaryFace (x.obj 0)).left.property
        rw [f.property] at hLower ⊢
        change degree _ ≤ k + 1 at hUpper
        omega)
      exact Or.inr fun j ↦
        ⟨AsSmall.down.map (x.map' 0 j.val (Nat.zero_le _) (Nat.le_of_lt_succ j.isLt)).unop ≫ eqToHom he₀.symm⟩

open Classical in
/-- The literal span of inclusions for one face is a strict pushout of simplicial sets. -/
theorem faceAttachment {k m : ℕ} {s : Finset (TopFace k m)}
    {f : TopFace k m} (hf : f ∉ s) :
    (faceBoundary.{u} f).BicartSq (stage s) (closedFace f) (stage (insert f s)) where
  sup_eq := faceAttachment_sup s f
  inf_eq := faceAttachment_inf hf

/-- The actual lower-bound slice inclusion retains each ordinal map. -/
@[expose] def widenSlice {a b : ℕ} (h : a ≤ b) (m : ℕ) : SemiSlice a m ⥤ SemiSlice b m where
  obj x :=
    let Y : SemiTruncated b := ⟨x.left.obj, x.left.property.trans h⟩
    CostructuredArrow.mk (S := semiTruncatedInclusion b) (Y := Y) x.hom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom) (CostructuredArrow.w f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance {a b : ℕ} (h : a ≤ b) (m : ℕ) : (widenSlice h m).Full where
  map_surjective f := ⟨CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom)
    (CostructuredArrow.w f), rfl⟩

instance {a b : ℕ} (h : a ≤ b) (m : ℕ) : (widenSlice h m).Faithful where
  map_injective {x y f g} e := by
    apply CostructuredArrow.ext
    apply ObjectProperty.hom_ext
    exact congrArg (fun z : (widenSlice h m).obj x ⟶ (widenSlice h m).obj y ↦ z.left.hom) e

/-- Postcomposition with the original injective face. -/
abbrev postFace (l : ℕ) {n m : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : SemiSlice l n ⥤ SemiSlice l m :=
  CostructuredArrow.map f

instance (l : ℕ) {n m : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : (postFace l f).Full where
  map_surjective g := by
    refine ⟨CostructuredArrow.homMk g.left ?_, rfl⟩
    apply (cancel_mono f).1
    rw [Category.assoc]
    exact CostructuredArrow.w g

instance (l : ℕ) {n m : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : (postFace l f).Faithful where
  map_injective {x y g h} e := by
    apply CostructuredArrow.ext
    exact congrArg (fun z : (postFace l f).obj x ⟶ (postFace l f).obj y ↦ z.left) e

private theorem widenSlice_obj_injective {a b : ℕ} (h : a ≤ b) (m : ℕ) :
    Function.Injective (widenSlice h m).obj := by
  intro x y hxy
  obtain ⟨X, g, rfl⟩ := CostructuredArrow.mk_surjective x
  obtain ⟨Y, f, rfl⟩ := CostructuredArrow.mk_surjective y
  have he : X = Y := by
    cases X
    cases Y
    congr 1
    exact congrArg (fun z ↦ z.left.obj) hxy
  subst Y
  have hc := congrArg (fun z : SemiSlice b m ↦
    (⟨z.left, z.hom⟩ : Σ x : SemiTruncated b, (semiTruncatedInclusion b).obj x ⟶ ⦋m⦌ₛ)) hxy
  have hf : g = f := eq_of_heq (Sigma.mk.inj_iff.1 hc).2
  subst f
  rfl

private theorem postFace_obj_injective (l : ℕ) {n m : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    Function.Injective (postFace l f).obj := by
  intro x y hxy
  obtain ⟨X, g, rfl⟩ := CostructuredArrow.mk_surjective x
  obtain ⟨Y, h, rfl⟩ := CostructuredArrow.mk_surjective y
  have he : X = Y := congrArg CostructuredArrow.left hxy
  subst Y
  have hc := congrArg (fun z : SemiSlice l m ↦
    (⟨z.left, z.hom⟩ : Σ x : SemiTruncated l, (semiTruncatedInclusion l).obj x ⟶ ⦋m⦌ₛ)) hxy
  have hf : g = h := (cancel_mono f).1 (eq_of_heq (Sigma.mk.inj_iff.1 hc).2)
  subst h
  rfl

private theorem mem_range_widenSlice {a b : ℕ} (h : a ≤ b) {m : ℕ} (x : SemiSlice b m) :
    (∃ t, (widenSlice h m).obj t = x) ↔ degree x ≤ a := by
  constructor
  · rintro ⟨t, rfl⟩
    exact t.left.property
  · intro hx
    obtain ⟨X, g, rfl⟩ := CostructuredArrow.mk_surjective x
    let Y : SemiTruncated a := ⟨X.obj, hx⟩
    exact ⟨CostructuredArrow.mk (S := semiTruncatedInclusion a) (Y := Y) g, rfl⟩

private theorem mem_range_postFace (k : ℕ) {m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : SemiSlice (k + 1) m) :
    (∃ t, (postFace (k + 1) f).obj t = x) ↔ Nonempty (x ⟶ (topFace f).val) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨CostructuredArrow.homMk (ObjectProperty.homMk t.hom) rfl⟩
  · rintro ⟨g⟩
    obtain ⟨X, h, rfl⟩ := CostructuredArrow.mk_surjective x
    refine ⟨CostructuredArrow.mk (S := semiTruncatedInclusion (k + 1)) (Y := X) g.left.hom, ?_⟩
    change CostructuredArrow.mk (S := semiTruncatedInclusion (k + 1)) (Y := X)
      (g.left.hom ≫ f) = CostructuredArrow.mk h
    exact congrArg CostructuredArrow.mk (CostructuredArrow.w g)

private theorem mem_range_boundary (k : ℕ) {m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : SemiSlice (k + 1) m) :
    (∃ t, ((widenSlice (Nat.le_succ k) (k + 1)) ⋙ postFace (k + 1) f).obj t = x) ↔
      degree x ≤ k ∧ Nonempty (x ⟶ (topFace f).val) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.left.property, (mem_range_postFace k f _).1 ⟨_, rfl⟩⟩
  · rintro ⟨h, hg⟩
    obtain ⟨t, rfl⟩ := (mem_range_postFace k f _).2 hg
    obtain ⟨t, rfl⟩ := (mem_range_widenSlice (Nat.le_succ k) t).2 h
    exact ⟨t, rfl⟩

private def literalSliceIso {l k m r : ℕ} (G : SemiSlice l r ⥤ SemiSlice (k + 1) m)
    [G.Full] [G.Faithful] (hG : Function.Injective G.obj) {P : SemiSlice (k + 1) m → Prop}
    (hP : ∀ a, (∃ t, G.obj t = a) ↔ P a) :
    nerve (rightSlice.{u} (semiTruncatedInclusion l) ⦋r⦌ₛ) ≅
      (selectedFaces P : SSet.{u}) := by
  let S := (raisedFunctor.{u} G).op
  let : (AsSmall.down : AsSmall.{u} (SemiSlice l r) ⥤ SemiSlice l r).IsEquivalence :=
    (AsSmall.equiv (C := SemiSlice l r)).isEquivalence_inverse
  let : (AsSmall.up : SemiSlice (k + 1) m ⥤ AsSmall.{u} (SemiSlice (k + 1) m)).IsEquivalence :=
    (AsSmall.equiv (C := SemiSlice (k + 1) m)).isEquivalence_functor
  let : S.Full := by dsimp only [S, raisedFunctor]; infer_instance
  let : S.Faithful := by dsimp only [S, raisedFunctor]; infer_instance
  let F := nerveMap S
  have hS : Function.Injective S.obj := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
    have he : G.obj a = G.obj b := congrArg ordinaryFace h
    cases hG he
    rfl
  let : Mono F := LeanFormalizations.Quasicategories.nerveMap_mono_of_injective S hS
  have hRange : Subcomplex.range F = selectedFaces P := by
    ext ⟨⟨d⟩⟩ x
    rw [mem_selectedFaces]
    change (∃ t, (nerveMap S).app (op ⦋d⦌) t = x) ↔ _
    constructor
    · rintro ⟨t, rfl⟩ i
      exact (hP _).1 ⟨AsSmall.down.obj (t.obj i).unop, rfl⟩
    · intro h
      exact LeanFormalizations.Quasicategories.lift_chain S x (fun i ↦ by
        obtain ⟨a, ha⟩ := (hP _).2 (h i)
        exact ⟨op (AsSmall.up.obj a), congrArg (fun b ↦ op (AsSmall.up.obj b)) ha⟩)
  exact asIso (Subcomplex.toRange F) ≪≫ Subcomplex.eqToIso hRange

private theorem literalSliceIso_hom_ι {l k m r : ℕ} (G : SemiSlice l r ⥤ SemiSlice (k + 1) m)
    [G.Full] [G.Faithful] (hG : Function.Injective G.obj) {P : SemiSlice (k + 1) m → Prop}
    (hP : ∀ a, (∃ t, G.obj t = a) ↔ P a) :
    (literalSliceIso.{u} G hG hP).hom ≫ (selectedFaces P).ι = nerveMap (raisedFunctor.{u} G).op := by
  unfold literalSliceIso
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

/-- The starting stage is the mounted slice with the lower dimension bound. -/
def emptyStageIso (k m : ℕ) :
    nerve (rightSlice.{u} (semiTruncatedInclusion k) ⦋m⦌ₛ) ≅ (stage (k := k) (m := m) ∅ : SSet.{u}) :=
  literalSliceIso (widenSlice (Nat.le_succ k) m) (widenSlice_obj_injective (Nat.le_succ k) m)
    (fun _ ↦ by simpa only [Finset.notMem_empty, false_and, exists_false, or_false] using
      mem_range_widenSlice (Nat.le_succ k) _)

/-- The closed face is the mounted slice over its actual ordinal, inserted by
postcomposition with the supplied injection. -/
def closedFaceIso (k : ℕ) {m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    nerve (rightSlice.{u} (semiTruncatedInclusion (k + 1)) ⦋k + 1⦌ₛ) ≅
      (closedFace (topFace f) : SSet.{u}) :=
  literalSliceIso (postFace (k + 1) f) (postFace_obj_injective _ f) (mem_range_postFace k f)

/-- The intersection is the actual lower-degree matching slice at the original
top-dimensional face. -/
def faceBoundaryIso (k : ℕ) {m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    nerve (rightSlice.{u} (semiTruncatedInclusion k) ⦋k + 1⦌ₛ) ≅
      (faceBoundary (topFace f) : SSet.{u}) :=
  literalSliceIso (widenSlice (Nat.le_succ k) (k + 1) ⋙ postFace (k + 1) f)
    ((postFace_obj_injective _ f).comp (widenSlice_obj_injective _ _)) (mem_range_boundary k f)

@[reassoc]
theorem emptyStageIso_hom_ι (k m : ℕ) :
    (emptyStageIso.{u} k m).hom ≫ (stage (k := k) (m := m) ∅).ι =
      nerveMap (raisedFunctor.{u} (widenSlice (Nat.le_succ k) m)).op :=
  literalSliceIso_hom_ι _ _ _

@[reassoc]
theorem closedFaceIso_hom_ι (k : ℕ) {m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    (closedFaceIso.{u} k f).hom ≫ (closedFace (topFace f)).ι =
      nerveMap (raisedFunctor.{u} (postFace (k + 1) f)).op :=
  literalSliceIso_hom_ι _ _ _

@[reassoc]
theorem faceBoundaryIso_hom_ι (k : ℕ) {m : ℕ} (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    (faceBoundaryIso.{u} k f).hom ≫ (faceBoundary (topFace f)).ι =
      nerveMap (raisedFunctor.{u} (widenSlice (Nat.le_succ k) (k + 1) ⋙ postFace (k + 1) f)).op :=
  literalSliceIso_hom_ι _ _ _

/-- The diagram uses the same semisimplicial restriction of the supplied simplicial object. -/
@[expose] def sliceDiagram {X : SSet.{u}} (n m : ℕ) (U : SimplexIndex.{u} ⟶ X) :
    nerve (rightSlice.{u} (semiTruncatedInclusion n) ⦋m⦌ₛ) ⟶ X :=
  nerveMap (rightSliceDiagram (semiTruncatedInclusion n) ⦋m⦌ₛ) ≫ semiSimplexInclusion ≫ U

/-- Agreement on the original simplicial truncation gives strict agreement
on each lower matching diagram. -/
theorem sliceDiagram_eq_of_truncatedRestriction {X : SSet.{u}} {U V : SimplexIndex.{u} ⟶ X}
    {k : ℕ} (h : nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op ≫ U =
      nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op ≫ V) (m : ℕ) :
    sliceDiagram k m U = sliceDiagram k m V := by
  let F : rightSlice.{u} (semiTruncatedInclusion k) ⦋m⦌ₛ ⥤ (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ :=
    (AsSmall.down ⋙ CostructuredArrow.proj (semiTruncatedInclusion k) ⦋m⦌ₛ ⋙
      toTruncated k ⋙ AsSmall.up).op
  exact congrArg (fun z ↦ nerveMap F ≫ z) h

/-- Evaluation on the closed face is the original slice diagram at its domain. -/
theorem closedFaceIso_diagram {X : SSet.{u}} (k : ℕ) {m : ℕ}
    (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) (U : SimplexIndex.{u} ⟶ X) :
    (closedFaceIso.{u} k f).hom ≫ (closedFace (topFace f)).ι ≫ sliceDiagram (k + 1) m U =
      sliceDiagram (k + 1) (k + 1) U := by
  rw [closedFaceIso_hom_ι_assoc, sliceDiagram, ← Category.assoc]
  rfl

/-- Evaluation on the intersection is the original matching diagram at the domain of the face. -/
theorem faceBoundaryIso_diagram {X : SSet.{u}} (k : ℕ) {m : ℕ}
    (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) (U : SimplexIndex.{u} ⟶ X) :
    (faceBoundaryIso.{u} k f).hom ≫ (faceBoundary (topFace f)).ι ≫ sliceDiagram (k + 1) m U =
      sliceDiagram k (k + 1) U := by
  rw [faceBoundaryIso_hom_ι_assoc, sliceDiagram, ← Category.assoc]
  rfl

/-- Evaluation on the empty stage retains the original lower-degree slice at the whole simplex. -/
theorem emptyStageIso_diagram {X : SSet.{u}} (k m : ℕ) (U : SimplexIndex.{u} ⟶ X) :
    (emptyStageIso.{u} k m).hom ≫ (stage (k := k) (m := m) ∅).ι ≫ sliceDiagram (k + 1) m U =
      sliceDiagram k m U := by
  rw [emptyStageIso_hom_ι_assoc, sliceDiagram, ← Category.assoc]
  rfl

/-- Exhausting the finite set of top faces recovers the whole original slice. -/
theorem stage_eq_top_of_forall {k m : ℕ} (s : Finset (TopFace k m)) (h : ∀ f, f ∈ s) :
    stage.{u} s = ⊤ := by
  apply top_unique
  rintro ⟨⟨d⟩⟩ x -
  rw [stage, mem_selectedFaces]
  intro i
  let a := ordinaryFace (x.obj i)
  by_cases hLow : degree a ≤ k
  · exact Or.inl hLow
  · have hTop : degree a = k + 1 := Nat.le_antisymm a.left.property
      (Nat.succ_le_of_lt (Nat.not_le.1 hLow))
    exact Or.inr ⟨⟨a, hTop⟩, h ⟨a, hTop⟩, rfl⟩

end

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
