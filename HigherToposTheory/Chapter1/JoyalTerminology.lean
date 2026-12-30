module

public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
/-!
# Joyal's two uses of categorical equivalence

For HTT Remark 1.1.5.15, use Definition 1.20 and Proposition 1.21 of André Joyal,
*The Theory of Quasi-Categories*. Strong equivalence means invertibility modulo
isomorphism of vertices of the actual internal-hom homotopy category, not a
deformation retraction through an arbitrary directed interval. The all-target and
two-target tests below use Mathlib's isomorphism-classes functor on that exact category.
Inner horn inclusions separate this condition from the usual fibrant-target test.
-/
@[expose] public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
universe u
namespace HigherToposTheory.JoyalTerminology

/-- Use the shared representation of an original simplicial map by its exponential vertex. -/
noncomputable abbrev vertex {X Y : SSet.{u}} (f : X ⟶ Y) := functionSpaceVertexEquiv X Y f
theorem vertex_formula {X Y : SSet.{u}} (f : X ⟶ Y) :
    vertex f = yonedaEquiv (MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f)) := by
  unfold vertex functionSpaceVertexEquiv
  simp only [Equiv.trans_apply, MonoidalClosed.curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, MonoidalClosed.curry', ← MonoidalClosed.curry_natural_left]
  congr 2

/-- Evaluate a family at the fixed vertex x, using the actual counit of the exponential. -/
def evalAt {X Y : SSet.{u}} (x : X _⦋0⦌) : (ihom X).obj Y ⟶ Y :=
  lift (SSet.const x) (𝟙 _) ≫ (ihom.ev X).app Y
theorem eval_vertex {X Y : SSet.{u}} (x : X _⦋0⦌) (f : X ⟶ Y) :
    (evalAt x).app _ (vertex f) = f.app _ x := by
  let p : X ⊗ (Δ[0] : SSet.{u}) ⟶ Y := fst _ _ ≫ f

  have hu := MonoidalClosed.uncurry_curry (A := X) (X := (Δ[0] : SSet.{u})) p
  rw [MonoidalClosed.uncurry_eq] at hu
  have hp := ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hu (op ⦋0⦌))
    ((x, stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) : (X ⊗ Δ[0]) _⦋0⦌)
  change ((ihom.ev X).app Y).app (op ⦋0⦌) ((SSet.const x).app _ (vertex f), vertex f) = _
  have hx : (SSet.const x).app _ (vertex f) = x := by
    change X.map _ x = x
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    rfl
  rw [hx]
  rw [vertex_formula]
  exact hp

/-- The two representatives specify the same Joyal τ₀ class. -/
def SameClass {X Y : SSet.{u}} (f g : X ⟶ Y) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk (vertex f) ≅ SSet.HomotopyCategory.mk (vertex g))


/-- An inverse represented by an actual map exists on both sides in S_τ₀. -/
def strong {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, SameClass (f ≫ g) (𝟙 X) ∧ SameClass (g ≫ f) (𝟙 Y)
theorem same_post {X Y Z : SSet.{u}} {f g : X ⟶ Y} (h : SameClass f g) (k : Y ⟶ Z) :
    SameClass (f ≫ k) (g ≫ k) := by
  obtain ⟨e⟩ := h
  have h' := (SSet.mapHomotopyCategory ((ihom X).map k)).mapIso e
  change SSet.HomotopyCategory.mk (((ihom X).map k).app _ (vertex f)) ≅
    SSet.HomotopyCategory.mk (((ihom X).map k).app _ (vertex g)) at h'
  simp only [vertex, functionSpaceVertexEquiv_post,functionSpaceVertexEquiv_post] at h'
  exact ⟨h'⟩
theorem same_pre {A X Y : SSet.{u}} {f g : X ⟶ Y} (h : SameClass f g) (k : A ⟶ X) :
    SameClass (k ≫ f) (k ≫ g) := by
  obtain ⟨e⟩ := h
  have h' := (SSet.mapHomotopyCategory ((MonoidalClosed.pre k).app Y)).mapIso e
  change SSet.HomotopyCategory.mk (((MonoidalClosed.pre k).app Y).app _ (vertex f)) ≅
    SSet.HomotopyCategory.mk (((MonoidalClosed.pre k).app Y).app _ (vertex g)) at h'
  rw [functionSpaceVertexEquiv_pre,functionSpaceVertexEquiv_pre] at h'
  exact ⟨h'⟩

/-- Isomorphism in the actual endomorphism homotopy category descends to a relation on maps. -/
def classesSetoid (A B : SSet.{u}) : Setoid (A ⟶ B) where
  r := SameClass
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩
abbrev Classes (A B : SSet.{u}) := Quotient (classesSetoid A B)

/-- Contravariant restriction of isoclasses of maps. -/
def restrict {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.{u}) : Classes B Q → Classes A Q :=
  Quotient.map (fun k ↦ f ≫ k) fun _ _ h ↦ same_pre h f
theorem strong_test_all {A B : SSet.{u}} {f : A ⟶ B} (h : strong f) (Q : SSet.{u}) :
    Function.Bijective (restrict f Q) := by
  obtain ⟨g, hl, hr⟩ := h
  have left : Function.LeftInverse (restrict g Q) (restrict f Q) := by
    intro v
    induction v using Quotient.inductionOn with | _ v =>
      apply Quotient.sound
      change SameClass (g ≫ f ≫ v) v
      simpa only [Category.assoc, Category.id_comp] using same_post hr v
  have right : Function.RightInverse (restrict g Q) (restrict f Q) := by
    intro v
    induction v using Quotient.inductionOn with | _ v =>
      apply Quotient.sound
      change SameClass (f ≫ g ≫ v) v
      simpa only [Category.assoc, Category.id_comp] using same_post hl v
  exact ⟨left.injective, right.surjective⟩


/-- Test surjectivity at the source and injectivity at the target to recover the inverse. -/
theorem strong_of_two_tests {A B : SSet.{u}} {f : A ⟶ B}
    (hA : Function.Surjective (restrict f A)) (hB : Function.Injective (restrict f B)) :
    strong f := by
  obtain ⟨q,hq⟩ := hA (Quotient.mk _ (𝟙 A))
  induction q using Quotient.inductionOn with | _ g =>
    have hl : SameClass (f ≫ g) (𝟙 A) := Quotient.exact hq
    refine ⟨g, hl, ?_⟩
    have eq : (Quotient.mk (classesSetoid B B) (g ≫ f)) = Quotient.mk _ (𝟙 B) := by
      apply hB
      apply Quotient.sound
      change SameClass (f ≫ g ≫ f) (f ≫ 𝟙 B)
      simpa only [Category.assoc, Category.id_comp, Category.comp_id] using same_post hl f
    exact Quotient.exact eq

/-- The quotient on map representatives is exactly the original τ₀ object of the exponential. -/
noncomputable def originalClasses (A B : SSet.{u}) :
    Classes A B ≃ (hoFunctor ⋙ isomorphismClasses).obj ((ihom A).obj B) :=
  Quotient.congr ((functionSpaceVertexEquiv A B).trans SSet.HomotopyCategory.objEquiv.symm) (fun _ _ ↦ Iff.rfl)

theorem restrict_intertwines {A B Q : SSet.{u}} (f : A ⟶ B) (a : Classes B Q) :
    originalClasses A Q (restrict f Q a) =
      (hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q) (originalClasses B Q a) := by
  induction a using Quotient.inductionOn with | _ g =>
    change Quotient.mk _ (SSet.HomotopyCategory.mk (vertex (f ≫ g))) =
      Quotient.mk _ (SSet.HomotopyCategory.mk (((MonoidalClosed.pre f).app Q).app _ (vertex g)))
    rw [show ((MonoidalClosed.pre f).app Q).app _ (vertex g) = vertex (f ≫ g) from functionSpaceVertexEquiv_pre ..]
theorem test_iff {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.{u}) :
    Function.Bijective (restrict f Q) ↔
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) := by
  rw [← (originalClasses A Q).comp_bijective (restrict f Q),
    ← (originalClasses B Q).bijective_comp ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q))]
  have e : (originalClasses A Q) ∘ restrict f Q =
      ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) ∘ (originalClasses B Q) :=
    funext (restrict_intertwines f)
  rw [e]

/-- Isomorphic families of maps into the nerve of a poset agree at each vertex. -/
theorem nerve_poset_rigid {X : SSet.{u}} {P : Type u} [PartialOrder P] (f g : X ⟶ nerve P)
    (h : SameClass f g) (x : X _⦋0⦌) : f.app _ x = g.app _ x := by
  obtain ⟨e⟩ := h
  let F := SSet.Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (evalAt x (Y := nerve P)))
  have t := F.mapIso e
  have eq : F.obj _ = F.obj _ := le_antisymm (leOfHom t.hom) (leOfHom t.inv)
  change nerveEquiv ((evalAt x).app _ (vertex f)) = nerveEquiv ((evalAt x).app _ (vertex g)) at eq
  rw [eval_vertex,eval_vertex] at eq
  exact nerveEquiv.injective eq
theorem simplex_rigid {X : SSet.{u}} {n : ℕ} (f g : X ⟶ Δ[n]) (h : SameClass f g) (x : X _⦋0⦌) :
    f.app _ x = g.app _ x := by
  let e := stdSimplex.isoNerve.{u} n
  exact (e.app _).toEquiv.injective (nerve_poset_rigid _ _ (same_post h e.hom) x)

/-- The top simplex of a horn omits a vertex other than k; an inverse up to τ₀ would hit them all. -/
theorem horn_not_right_inverse (n : ℕ) (k : Fin (n + 1)) :
    ¬∃ r, SameClass (r ≫ (horn.{u} n k).ι) (𝟙 (Δ[n] : SSet.{u})) := by
  rintro ⟨r, hr⟩
  let z : (Δ[n] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  let t := r.app _ z
  obtain ⟨i, _, hi⟩ := (mem_horn_iff_notMem_range t.val k).mp t.prop
  apply hi
  refine ⟨i, ?_⟩
  let a := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  have h := simplex_rigid (r ≫ (horn n k).ι) (𝟙 _) hr ((Δ[n] : SSet.{u}).map a z)
  have hn := (r ≫ (horn n k).ι).naturality_apply a z
  exact congrArg (fun v : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ v 0) (hn.symm.trans h)

theorem horn_not_strong (n : ℕ) (k : Fin (n + 1)) : ¬ strong (horn.{u} n k).ι :=
  fun ⟨g, _, hr⟩ ↦ horn_not_right_inverse n k ⟨g, hr⟩

theorem strong_iff_all {A B : SSet.{u}} (f : A ⟶ B) :
    strong f ↔ ∀ Q, Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) :=
  ⟨fun h Q ↦ (test_iff f Q).mp (strong_test_all h Q), fun h ↦
    strong_of_two_tests ((test_iff f A).mpr (h A)).surjective ((test_iff f B).mpr (h B)).injective⟩

/-- This applies in particular to the family of quasicategories when both endpoints belong to it. -/
theorem strong_iff_family_of_mem {A B : SSet.{u}} (f : A ⟶ B) (P : SSet.{u} → Prop)
    (hA : P A) (hB : P B) :
    strong f ↔ ∀ Q, P Q → Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) :=
  ⟨fun h Q _ ↦ (strong_iff_all f).mp h Q, fun h ↦
    strong_of_two_tests ((test_iff f A).mpr (h A hA)).surjective ((test_iff f B).mpr (h B hB)).injective⟩
theorem strong_of_iso {A B : SSet.{u}} (e : A ≅ B) : strong e.hom := by
  refine ⟨e.inv, ?_, ?_⟩
  · rw [e.hom_inv_id]; exact ⟨Iso.refl _⟩
  · rw [e.inv_hom_id]; exact ⟨Iso.refl _⟩
end HigherToposTheory.JoyalTerminology
