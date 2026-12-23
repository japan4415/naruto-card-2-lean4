-- Existing browser-hosted matches do not have a private server journal.
ALTER TABLE matches ADD COLUMN expires INTEGER NOT NULL DEFAULT 0;
